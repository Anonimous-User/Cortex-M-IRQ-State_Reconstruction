"""Register liveness derived from instruction footprints.
All branch/address/store operands retained; no general slicing or path deletion.
Memory splitting only for leaf functions with proven fixed read-only footprints.
"""
from collections import defaultdict,deque,Counter
import irq_analysis_core as M
import dependency_graph as G

ALL=frozenset(range(16)); ALWAYS=frozenset((13,14,15)); ABI=frozenset(M.CALL_CLOBBERED)|ALWAYS
PURE={'scalar','arith','maskread','maskwrite','compare','branch','predicate','pass'}

class Liveness:
    def __init__(self,fs,g=None):
        self.fs=fs;self.g=g or G.Upfront(fs).build().refine();self.stats=Counter();self.live={};self.reads={};self.dead={}
        for n,f in fs.items():
            d=self.g.info[n];roles=d['roles']; self.reads[n]=self.read_footprint(f,roles)
            self.dead[n]=self.dead_memory(f,roles)
        # Monotone fixed point, start with conservative all-argument calls.
        entries={n:ALL for n in fs}
        for _ in range(16):
            new={}; tables={}
            for n,f in fs.items():
                tables[n]=self.solve(f,self.g.info[n]['roles'],entries)
                new[n]=tables[n].get(f.entry,ALL)
            self.live=tables
            if new==entries:break
            entries=new
        self.stats['read_only_fixed_functions']=sum(v is not None for v in self.reads.values())
        self.stats['register_slots']=sum(13 for t in self.live.values() for _ in t)
        self.stats['dead_register_slots']=sum(len(set(range(13))-v) for t in self.live.values() for v in t.values())
        self.stats['dead_memory_points']=sum(bool(v) for t in self.dead.values() for v in t.values())
    def solve(self,f,roles,entries):
        pred=defaultdict(set)
        for e in roles:
            for s in f.insns[e].succs:
                if s in roles:pred[s].add(e)
        live={e:ALWAYS for e in roles};q=deque(roles);pending=set(q)
        while q:
            e=q.popleft();pending.remove(e);i=f.insns[e];role,r,w=roles[e]
            out=set().union(*(live[s] for s in i.succs if s in live))|set(ALWAYS)
            if i.is_return:out|=ABI
            if i.unresolved_exit or any(s not in live for s in i.succs) or (not i.succs and not i.is_return):out|=ALL
            if i.is_call:
                if i.callee not in entries or i.callee in M.CONFIG['mask_neutral'] or i.unresolved_exit:
                    reads=ALL;writes=set()
                else:
                    # A resolved call observes its own input dependencies; the
                    # caller's live callee-saved registers pass through unchanged.
                    reads=entries[i.callee];writes=set(M.CALL_CLOBBERED)
            elif role=='opaque':reads=ALL;writes=set()
            else:
                reads={x for x in r if type(x)==int};writes={x for x in w if type(x)==int}
                # Grouped/unsupported forms: keep all operands and do not kill
                # potentially preserved outputs if transfer is not fully modeled.
                if role in ('read_only','memory_write') or i.mn in ('adc','adcs','sbc','sbcs','adr'):
                    reads|=G.regs(i.ops);writes=set()
            v=frozenset((out-(writes if not i.cond else set()))|set(reads)|set(ALWAYS))
            if v!=live[e]:
                live[e]=v
                for p in pred[e]:
                    if p not in pending:q.append(p);pending.add(p)
        return live
    def simple_spans(self,f,roles):
        """Must addresses with tiny trusted constant subset, all paths, no
        memory-derived constants. Cross-check graph facts, never inject values."""
        pred=defaultdict(set)
        for e in roles:
            for s in f.insns[e].succs:
                if s in roles:pred[s].add(e)
        incoming={f.entry:(None,)*16};q=deque([f.entry]);spans={}
        while q:
            e=q.popleft();a=incoming[e];v=list(a);i=f.insns[e];m,o=i.mn,i.ops;role,r,w=roles[e]
            if role in ('opaque','call'):v=[None]*16
            else:
                for x in w:
                    if type(x)==int:v[x]=None
                if m in ('mov','movs','movw','ldr') and len(o)==2 and o[0][0]=='reg' and o[0][1]<15:
                    if o[1][0]==('lit' if m=='ldr' else 'imm'):v[o[0][1]]=o[1][1]&0xffffffff
                    elif m!='ldr' and o[1][0]=='reg':v[o[0][1]]=a[o[1][1]]
                elif m=='movt' and len(o)==2 and o[0][0]=='reg' and o[1][0]=='imm' and a[o[0][1]] is not None:
                    v[o[0][1]]=(a[o[0][1]]&65535)|((o[1][1]&65535)<<16)
            if i.cond:v=[x if x==y else None for x,y in zip(a,v)]
            span=G.scalar_span(i,role,a.__getitem__)
            if span is not None and self.g.info[f.name]['facts'].get(e)==span:spans[e]=span
            else:spans.pop(e,None)
            for s in i.succs:
                if s not in roles:continue
                old=incoming.get(s);new=tuple(v) if old is None else tuple(x if x==y else None for x,y in zip(old,v))
                if new!=old:incoming[s]=new;q.append(s)
        return spans
    def read_footprint(self,f,roles):
        if not roles:return None
        spans=self.simple_spans(f,roles);reads=set()
        for e,(role,_,_) in roles.items():
            i=f.insns[e]
            if i.unresolved_exit or i.is_call or (not i.succs and not i.is_return) or any(s not in roles for s in i.succs):return None
            if role=='load':
                if i.ops[1][0]=='lit':continue
                if i.ops[1][0] not in ('mem','memx') or e not in spans:return None
                reads.add(spans[e])
            elif role not in PURE:return None
        return frozenset(reads)
    def dead_memory(self,f,roles):
        # A fact can be omitted only when a guaranteed overwrite precedes any
        # possible load, call, or return. No memory effects are skipped.
        spans=self.simple_spans(f,roles);dead={e:frozenset() for e in roles};pred=defaultdict(set)
        for e in roles:
            for s in f.insns[e].succs:
                if s in roles:pred[s].add(e)
        q=deque(roles);pending=set(q)
        while q:
            e=q.popleft();pending.remove(e);i=f.insns[e];role=roles[e][0]
            if i.is_return or i.is_call or i.unresolved_exit or not i.succs or any(s not in roles for s in i.succs):v=frozenset()
            elif role in PURE or (role=='load' and i.ops[1][0]=='lit'):
                v=frozenset.intersection(*(dead[s] for s in i.succs))
            elif role=='store' and not i.cond and e in spans and G.ordinary_sram(spans[e]) and i.ops[1][0] in ('mem','memx'):
                # Stop propagation of later kills at other memory operations.
                v=frozenset([spans[e]])
            else:v=frozenset()
            if v!=dead[e]:
                dead[e]=v
                for p in pred[e]:
                    if p not in pending:q.append(p);pending.add(p)
        return dead
    def project(self,n,e,st):
        live=self.live.get(n,{}).get(e,ALL);kills=self.dead.get(n,{}).get(e,())
        # Normalize omitted register values to TOP, not absent (consistent keys).
        regs={r:(v if r in live else M.VALUE_TOP) for r,v in st.regs.items()}
        mem={k:v for k,v in st.mem.items() if not any(a<=k[0] and k[0]+k[1]<=a+s for a,s in kills)}
        self.stats['projection_calls']+=1
        self.stats['register_values_dropped']+=sum(v!=M.VALUE_TOP and r not in live for r,v in st.regs.items())
        self.stats['memory_values_dropped']+=len(st.mem)-len(mem)
        if regs==st.regs and mem==st.mem:return st
        return M.State(st.p,st.b,regs,mem,st.nv,st.fx,st.flags)
    def packed(self,n,e,p):
        if p.single is not None:
            s=self.project(n,e,p.single)
            return p if s is p.single else M.CorrelatedState([s],p.limit,p.widened)
        return M.CorrelatedState((self.project(n,e,s) for s in p.expand()),p.limit,p.widened)
    def split(self,n,st):
        reads=self.reads.get(n)
        if reads is None:return st,{}
        use={k:v for k,v in st.mem.items() if any(G.overlap(k,s) for s in reads)}
        preserved={k:v for k,v in st.mem.items() if k not in use}
        self.stats['call_memory_values_excluded']+=len(preserved)
        if not preserved:return st,{}
        return M.State(st.p,st.b,dict(st.regs),use,st.nv,st.fx,st.flags),preserved
