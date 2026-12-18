"""Root-relative stack coordinates with explicit namespace and alias invalidation.
Relative slots are internal signed-offset keys encoded outside the 32-bit address
space, never concrete addresses. Valid stack-derived accesses assumed within
SRAM (same stack discipline as 6G.5); no proof of physical frame disjointness.
"""
import irq_analysis_core as M
from value_and_sparse_memory import SparseMemory
import dependency_primitives as P

# Fixed namespace for an unknown root's initial SP. The root-relative coordinate
# follows resolved calls. Offsets bounded by SRAM extent; no modular aliasing.
REL_BASE=-(1<<64)

def relative_key(k):
    return k[0]<0

def has_relative(st):
    return any(relative_key(k) for k in st.mem) or any(v[0]=='sp' for v in st.regs.values())

class HybridMemory(SparseMemory):
    relative_stack=True
    def seed_root(self,st):
        if st.regs.get(13,M.VALUE_TOP)[0]!='unres':return st
        regs=dict(st.regs);regs[13]=('sp',0)
        self.stats['relative_roots']+=1
        return M.State(st.p,st.b,regs,st.mem,st.nv,st.fx,st.flags)
    def rel_addr(self,offset,size):
        # An offset exceeding SRAM extent cannot denote a valid access within
        # the assumed stack region. Do not create a relative fact in that case.
        extent=self.hi-self.lo
        return REL_BASE+offset if -extent<offset and offset+size<=extent else None
    def bound(self,mem):
        if len(mem)>self.max_slots:
            self.stats['slot_cap_drops']+=1
            keep=sorted(mem,key=lambda k:(k not in self.slots,k))[:self.max_slots]
            for k in set(mem)-set(keep):del mem[k]
        self.stats['peak_slots']=max(self.stats['peak_slots'],len(mem))
    def store(self,mem,a,s,v,strong=True):
        # A concrete SRAM/bit-band write might also hit an unknown absolute
        # stack address. Never preserve relative slots merely due to namespace.
        if self.in_sram(a,s) or (0x22000000<=a and a+s<=0x24000000):
            for k in list(mem):
                if relative_key(k):
                    del mem[k];self.stats['relative_alias_kills']+=1
        super().store(mem,a,s,v,strong)
    def relative_store(self,mem,a,s,v):
        # Conversely, a relative write may hit any concrete SRAM fact.
        for k in list(mem):
            if not relative_key(k):
                del mem[k];self.stats['absolute_alias_kills']+=1
        M.mem_store(mem,a,s,v)
        self.stats['relative_stores']+=1
        self.bound(mem)
    def transfer(self,i,st,ctx,base):
        m,o=i.mn,i.ops
        if m in ('push','pop') and len(o)==1 and o[0][0]=='reglist' and 13 not in o[0][1]:
            sp=st.regs.get(13,M.VALUE_TOP);lst=sorted(o[0][1]);sz=4*len(lst)
            if sp[0]=='sp' and lst and (m!='push' or 15 not in lst):
                offset=sp[1]-sz if m=='push' else sp[1]
                a=self.rel_addr(offset,sz);regs=dict(st.regs);mem=dict(st.mem)
                if a is None:
                    regs[13]=M.VALUE_TOP;mem={}
                    if m=='push':nv,fx=M.unknown_store(st.nv,st.fx,ctx,i.ea)
                    else:
                        nv,fx=st.nv,st.fx
                        for r in lst:
                            if r!=15:regs[r]=M.VALUE_TOP
                    return M.State(st.p,st.b,regs,mem,nv,fx,st.flags)
                for j,r in enumerate(lst):
                    if m=='push':self.relative_store(mem,a+4*j,4,regs.get(r,M.VALUE_TOP))
                    elif r!=15:
                        regs[r]=M.mem_load(mem,a+4*j,4,False)
                        if (a+4*j,4) in mem:self.stats['relative_loads']+=1
                regs[13]=('sp',offset if m=='push' else offset+sz)
                return M.State(st.p,st.b,regs,mem,st.nv,st.fx,st.flags)
        # Malformed relative PUSH/POP must not fall through to the legacy
        # frame-offset memory namespace.
        if m in ('push','pop') and st.regs.get(13,M.VALUE_TOP)[0]=='sp':
            regs=dict(st.regs);regs[13]=M.VALUE_TOP
            if m=='push':nv,fx=M.unknown_store(st.nv,st.fx,ctx,i.ea)
            else:
                nv,fx=st.nv,st.fx
                for r in range(15):regs[r]=M.VALUE_TOP
            return M.State(st.p,st.b,regs,{},nv,fx,st.flags)
        if m in P.LOAD|P.STORE and len(o)==2 and o[0][0]=='reg' and o[1][0] in ('mem','memx'):
            kind,off=M.store_target(st.regs,o[1])
            if kind=='stack':
                size=(P.LOAD if m in P.LOAD else P.STORE)[m];a=self.rel_addr(off,size)
                regs=dict(st.regs);mem=dict(st.mem);nv,fx=st.nv,st.fx
                if m in P.LOAD:
                    regs[o[0][1]]=M.mem_load(mem,a,size,m in ('ldrsb','ldrsh')) if a is not None else M.VALUE_TOP
                    if a is not None and (a,size) in mem:self.stats['relative_loads']+=1
                elif a is None:
                    mem={};nv,fx=M.unknown_store(nv,fx,ctx,i.ea)
                else:self.relative_store(mem,a,size,M._val(st.regs,o[0]))
                return M.State(st.p,st.b,regs,mem,nv,fx,st.flags)
        return super().transfer(i,st,ctx,base)
