"""Value transfer operations and sparse SRAM retention. No graph facts are injected as values.
Memory mode tracks concrete SRAM slots only, under the captured target's direct
physical address model and synchronous execution assumptions. Unknown SP is
unknown; no invented absolute frame. All unresolved calls clear SRAM facts.
"""
from collections import Counter
from itertools import product
import irq_analysis_core as M
import instruction_effects as E
import dependency_primitives as P
import dependency_graph as G
import hardware_profiles as H

def arithmetic_footprint(i):
    if i.mn in ('rbit','clz') and not i.is_call and not i.is_return and not i.unresolved_exit and len(i.ops)==2 and all(E.reg(o) for o in i.ops):
        return 'arith',{i.ops[1][1]},{i.ops[0][1]}
    f=E.footprint(i)
    return f if f and f[0]=='arith' else None

def arithmetic(i,st):
    f=arithmetic_footprint(i)
    if f is None:return None
    regs=dict(st.regs); reads=sorted(r for r in f[1] if type(r)==int)
    opts=[M._const_members(regs.get(r,M.VALUE_TOP)) for r in reads]
    count=1
    for o in opts:count*=len(o) if o else 0
    for r in f[2]:
        if type(r)!=int:continue
        results=set()
        if 0<count<=4*M.CONFIG['max_set']:
            for xs in product(*opts):
                read=dict(zip(reads,xs)).get
                v=P.unary(i.mn,read(i.ops[1][1])) if i.mn in ('rbit','clz') else E.evaluate(i,r,read)
                if v is None:results.clear();break
                results.add(M.C(v))
                if len(results)>M.CONFIG['max_set']:results.clear();break
        regs[r]=M.value_from_members(results) if results else M.VALUE_TOP
    return M.State(st.p,st.b,regs,st.mem,st.nv,st.fx)

class SparseMemory:
    def __init__(self,slots,root_sp,sram=None,stack_bytes=4096,max_slots=128):
        self.slots=frozenset(slots);self.root_sp=dict(root_sp);self.lo,self.hi=H.ACTIVE.ram if sram is None else sram
        self.stack_bytes=stack_bytes;self.max_slots=max_slots;self.stats=Counter();self.resolved=set();self.recovered_loads=set()
        if not (H.ACTIVE.graph_ram[0]<=self.lo<self.hi<=H.ACTIVE.graph_ram[1]) or any(not self.lo<sp<=self.hi for sp in root_sp.values()):raise ValueError('invalid SRAM map')
        self.slots=frozenset((a,s) for a,s in self.slots if self.in_sram(a,s))
        self.stack_windows=tuple((max(self.lo,sp-stack_bytes),sp) for sp in root_sp.values())
    def in_sram(self,a,s):return self.lo<=a and a+s<=self.hi
    def wanted(self,a,s):return (a,s) in self.slots or any(lo<=a and a+s<=hi for lo,hi in self.stack_windows)
    def invalidate(self,mem,a,s):
        for k in list(mem):
            if k[0]<a+s and a<k[0]+k[1]:del mem[k]
    def store(self,mem,a,s,v,strong=True):
        if not 0<=a<=2**32-s:mem.clear();return
        if self.in_sram(a,s):
            self.invalidate(mem,a,s)
            if strong and self.wanted(a,s) and M._const_members(v) is not None:
                M.mem_store(mem,a,s,v);self.stats['retained_stores']+=1
        elif H.ACTIVE.sram_alias(a,s):
            # SRAM bit-band alias: conservative byte invalidation. No bit value reconstruction.
            self.invalidate(mem,0x20000000+((a-0x22000000)//32),1+((a+s-1-0x22000000)//32)-((a-0x22000000)//32))
        elif (0x40000000<=a and a+s<=0x60000000) or (0xe0000000<=a and a+s<=0xe0100000) or H.ACTIVE.flash_span(a,s):
            pass # target direct memory map; DMA, remap, exceptions outside model
        else:mem.clear()
        if len(mem)>self.max_slots:
            self.stats['slot_cap_drops']+=1
            # Keep selected exact slots first, then smallest addresses; dropping is safe.
            keep=sorted(mem,key=lambda k:(k not in self.slots,k))[:self.max_slots]
            for k in set(mem)-set(keep):del mem[k]
        self.stats['peak_slots']=max(self.stats['peak_slots'],len(mem))
    def transfer(self,i,st,ctx,base):
        m,o=i.mn,i.ops
        # Known concrete SP replaces relative stack offsets in this mode.
        if m in ('push','pop') and len(o)==1 and o[0][0]=='reglist' and 13 not in o[0][1]:
            sp=M._const_members(st.regs.get(13,M.VALUE_TOP));regs=dict(st.regs);mem=dict(st.mem);lst=sorted(o[0][1]);sz=4*len(lst)
            if sp is not None and len(sp)==1 and lst and (m!='push' or 15 not in lst):
                a=sp[0]-sz if m=='push' else sp[0]
                if self.in_sram(a,sz):
                    for j,r in enumerate(lst):
                        if m=='push':self.store(mem,a+4*j,4,regs.get(r,M.VALUE_TOP))
                        elif r!=15:regs[r]=M.mem_load(mem,a+4*j,4,False)
                    regs[13]=M.C(a if m=='push' else a+sz)
                    return M.State(st.p,st.b,regs,mem,st.nv,st.fx)
            # Unresolved stack write may alias SRAM and, outside the assumed
            # architectural stack discipline, NVIC. Keep existing ABI stack
            # assumption for NVIC, but do not preserve SRAM facts across push.
            out=base(i,st,ctx)
            if m=='pop':out.mem=dict(st.mem)
            return out
        out=base(i,st,ctx)
        if m in P.LOAD|P.STORE and len(o)==2 and o[0][0]=='reg' and o[1][0] in ('mem','memx'):
            kind,addrs=M.store_target(st.regs,o[1]);size=(P.LOAD if m in P.LOAD else P.STORE)[m]
            if kind=='addrs' and addrs:
                if m in P.LOAD:
                    if all(self.in_sram(a,size) and (a,size) in st.mem for a in addrs):
                        vs=[M.mem_load(st.mem,a,size,m in ('ldrsb','ldrsh')) for a in addrs]
                        v=vs[0]
                        for x in vs[1:]:v=M.join_value(v,x)
                        out.regs[o[0][1]]=v
                        self.stats['recovered_loads']+=1;self.recovered_loads.add((ctx.func_name,i.ea))
                else:
                    mem=dict(st.mem);v=M._val(st.regs,o[0]);strong=len(set(addrs))==1
                    for a in set(addrs):self.store(mem,a,size,v,strong)
                    out.mem=mem;self.resolved.add((ctx.func_name,i.ea))
            elif m in P.STORE:out.mem={}
        elif m=='msr' and any(x[0]=='special' and x[1] in ('MSP','PSP','CONTROL') for x in o):
            out.regs[13]=M.VALUE_TOP;out.mem={}
            ctx.note(i.ea,'D6 experimental: stack selection/write unresolved; sparse memory discarded')
        elif m not in P.LOAD|P.STORE and G.classify(i)[0]=='opaque' and not M._is_branch(i):
            # No stale SRAM fact across an instruction with unknown effects.
            out.mem={}
            out.regs={r:M.VALUE_TOP for r in out.regs}
            ctx.note(i.ea,"D6 experimental: opaque register/memory effect; sparse facts discarded")
        return out

def select_slots(g,idx,root_sp,roots,targets):
    # Structural candidate slots, not externally supplied values. Include all
    # exact SRAM loads identified by upfront graph; enrich with successful
    # matched address-query memory demands in the requested functions.
    slots={span for d in g.info.values() for ea,span in d['facts'].items() if d['roles'][ea][0]=='load' and G.ordinary_sram(span)}
    local=len(slots);demands=0;cuts={}
    from matched_dependencies import Matched
    for n in targets:
        if n not in g.info:raise ValueError('unknown demand function '+n)
        contexts,cut=idx.contexts(n,roots);cuts[n]=cut
        for c in contexts:
            for e,role in g.info[n]['roles'].items():
                if role[0]!='store':continue
                ev=Matched(idx,root_sp=root_sp);v=ev.query_store(c,e)
                if type(v)!=int:continue
                for k in ev.memo:
                    if k[0]=='mem' and type(k[3])==int and G.ordinary_sram((k[3],k[4])):
                        slots.add((k[3],k[4]));demands+=1
    return slots,dict(local_exact_load_slots=local,matched_memory_demands=demands,selected_slots=len(slots),context_cuts=cuts)
