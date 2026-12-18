"""Exact projection of packed common/delta abstract state entries.
Maps omitted register values to TOP (not absent), drops only the existing
liveness policy's proven dead memory facts. Does not introduce new pruning.
"""
import irq_analysis_core as M
from symbolic_memory_summaries import SymbolicLiveness
from register_liveness import ALL

class CompressedLiveness(SymbolicLiveness):
    def project(self,n,e,st):
        live=self.live.get(n,{}).get(e,ALL);kills=self.dead.get(n,{}).get(e,())
        dead_r=[r for r,v in st.regs.items() if r not in live and v!=M.VALUE_TOP]
        dead_m=[k for k in st.mem if any(a<=k[0] and k[0]+k[1]<=a+s for a,s in kills)] if kills else []
        self.stats['projection_calls']+=1
        self.stats['register_values_dropped']+=len(dead_r)
        self.stats['memory_values_dropped']+=len(dead_m)
        if not dead_r and not dead_m:
            self.stats['projection_noops']+=1
            return st
        regs=dict(st.regs) if dead_r else st.regs
        for r in dead_r:regs[r]=M.VALUE_TOP
        mem=dict(st.mem) if dead_m else st.mem
        for k in dead_m:del mem[k]
        return M.State(st.p,st.b,regs,mem,st.nv,st.fx,st.flags)
    def packed(self,n,e,p):
        if p.single is not None:
            s=self.project(n,e,p.single)
            if s is p.single:return p
            result=M.CorrelatedState.__new__(M.CorrelatedState)
            result.single,result.common,result.deltas=s,None,None
            result.limit,result.widened=p.limit,p.widened
            return result
        live=self.live.get(n,{}).get(e,ALL);kills=self.dead.get(n,{}).get(e,())
        def transform(entries):
            drop_r=drop_m=0;out=set()
            for (name,k),v in entries:
                if name=='regs' and k not in live and v!=M.VALUE_TOP:
                    v=M.VALUE_TOP;drop_r+=1
                elif name=='mem' and kills and any(a<=k[0] and k[0]+k[1]<=a+s for a,s in kills):
                    drop_m+=1;continue
                out.add(((name,k),v))
            return frozenset(out),drop_r,drop_m
        count=len(p.deltas);common,nr,nm=transform(p.common)
        nr*=count;nm*=count;ds=set()
        for d in p.deltas:
            x,r,m=transform(d);ds.add(x);nr+=r;nm+=m
        self.stats['projection_calls']+=count
        self.stats['register_values_dropped']+=nr
        self.stats['memory_values_dropped']+=nm
        self.stats['packed_projections']+=1
        if not nr and not nm:
            self.stats['projection_noops']+=count
            return p
        # Mapped deltas may become identical or acquire shared entries. Move
        # all such entries into common; the result is the canonical packing
        # of the transformed exact alternatives. Projection cannot add states.
        self.stats['alternatives_collapsed']+=count-len(ds)
        result=M.CorrelatedState.__new__(M.CorrelatedState)
        result.limit,result.widened=p.limit,p.widened
        if len(ds)==1:
            result.single=M._unpack_entries(common|next(iter(ds)))
            result.common=result.deltas=None
        else:
            shared=frozenset.intersection(*ds)
            result.single=None;result.common=common|shared
            result.deltas=frozenset(d-shared for d in ds)
        return result
