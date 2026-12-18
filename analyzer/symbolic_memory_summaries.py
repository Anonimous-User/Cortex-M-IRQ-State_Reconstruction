"""Reusable symbolic may-access summaries for cache projection.
A summary is an overapproximation of every reachable CFG memory access, not
an unordered write replay. The existing evaluator executes ordered effects.
Unknown, recursive, unsupported and memory-derived address expressions reject
projection. No inferred address is injected into the value evaluator.
"""
from dataclasses import dataclass
from collections import deque, Counter
import irq_analysis_core as M
import hardware_profiles as H
import dependency_graph as G
import dependency_primitives as P
from register_liveness import Liveness, PURE
MASK=0xffffffff

@dataclass(frozen=True)
class Access:
    site: int
    kind: str
    address: object  # integer or (entry register, signed/modular displacement)
    width: int
    stack: bool=False
    chain: tuple=()

@dataclass(frozen=True)
class Summary:
    accesses: tuple
    exit_sp: object


def offset(v,d):
    if type(v)==int:return (v+d)&MASK
    if isinstance(v,tuple):return (v[0],(v[1]+d)&MASK)
    return None

def substitute(v,regs):
    return offset(regs[v[0]],v[1]) if isinstance(v,tuple) else v

def scalar(i,a):
    m,o=i.mn,i.ops
    if m in ('mov','movs','movw') and len(o)==2 and o[1][0] in ('imm','reg'):
        return a[o[1][1]] if o[1][0]=='reg' else o[1][1]&MASK
    if m in ('add','adds','addw','sub','subs','subw') and len(o) in (2,3) and o[-2][0]=='reg' and o[-1][0]=='imm':
        return offset(a[o[-2][1]],o[-1][1]*(-1 if m.startswith('sub') else 1))
    if m=='movt' and len(o)==2 and type(a[o[0][1]])==int and o[1][0]=='imm':
        return (a[o[0][1]]&65535)|((o[1][1]&65535)<<16)
    return None

class Summaries:
    def __init__(self,fs,g,max_effects=256):
        self.fs=fs;self.g=g;self.max_effects=max_effects;self.plans={};self.active=set();self.reasons=Counter()
        for n in fs:self.get(n)
    def get(self,n):
        if n in self.plans:return self.plans[n]
        if n in self.active or n not in self.fs or n in M.CONFIG['mask_neutral']:return None
        # Bound Python recursion independently of firmware call depth.
        if len(self.active)>=64:return None
        self.active.add(n)
        try:self.plans[n]=self.build(n)
        finally:self.active.remove(n)
        return self.plans[n]
    def fail(self,why):self.reasons[why]+=1;return None
    def build(self,n):
        f=self.fs[n];roles=self.g.info[n]['roles'];incoming={f.entry:tuple((r,0) if r<14 else None for r in range(16))};q=deque([f.entry]);events={};exits={}
        if f.entry not in roles:return self.fail('empty')
        while q:
            e=q.popleft();a=incoming[e];v=list(a);i=f.insns[e];role,_,writes=roles[e];o=i.ops;m=i.mn;access=[]
            if i.unresolved_exit or any(s not in roles for s in i.succs) or (not i.succs and not i.is_return):return self.fail('incomplete CFG')
            for r in writes:
                if type(r)==int:v[r]=None
            if i.is_call:
                child=self.get(i.callee)
                if child is None:return self.fail('unknown child')
                for x in child.accesses:
                    addr=substitute(x.address,a)
                    if addr is None:return self.fail('unknown nested address')
                    access.append(Access(x.site,x.kind,addr,x.width,x.stack,(e,)+x.chain))
                v[13]=substitute(child.exit_sp,a)
            elif role=='scalar':v[o[0][1]]=scalar(i,a)
            elif role=='load' and o[1][0]=='lit':v[o[0][1]]=o[1][1]&MASK
            elif role in ('load','store'):
                op=o[1]
                if op[0]=='mem':addr=offset(a[op[1]],op[2])
                elif op[0]=='memx' and type(a[op[2]])==int:addr=offset(a[op[1]],a[op[2]]<<op[3])
                else:return self.fail('unsupported address form')
                if addr is None:return self.fail('unknown address')
                access.append(Access(e,role,addr,(P.LOAD if role=='load' else P.STORE)[m]))
            elif role in ('push','pop'):
                size=4*len(o[0][1]);addr=offset(a[13],-size if role=='push' else 0)
                if addr is None or not size:return self.fail('unknown stack')
                access.append(Access(e,'store' if role=='push' else 'load',addr,size,True))
                v[13]=offset(a[13],-size if role=='push' else size)
            elif role not in PURE:return self.fail('unsupported effect')
            # Every possible executed access retained. Conditional returns use
            # executed SP for return and merge skip/execute for local edges.
            events[e]=access
            if i.is_return:exits[e]=v[13]
            if i.cond:v=[x if x==y else None for x,y in zip(a,v)]
            for s in i.succs:
                old=incoming.get(s);new=tuple(v) if old is None else tuple(x if x==y else None for x,y in zip(old,v))
                if old!=new:incoming[s]=new;q.append(s)
        if not exits:return self.fail('no return')
        accesses=tuple(x for e in sorted(events) for x in events[e])
        if len(accesses)>self.max_effects:return self.fail('effect cap')
        return Summary(accesses,P.join(exits.values()))
    def instantiate(self,n,st,mem):
        plan=self.plans.get(n)
        if plan is None:return None
        spans=[]
        for x in plan.accesses:
            if isinstance(x.address,tuple):
                r,d=x.address;vs=M._const_members(st.regs.get(r,M.VALUE_TOP))
                # Require singleton input. Avoid cross-product explosion and
                # stack fallbacks that clear all SRAM facts.
                if vs is None or len(vs)!=1:return None
                a=(vs[0]+d)&MASK
            else:a=x.address
            s=x.width
            if not 0<=a<=2**32-s:return None
            if mem.in_sram(a,s):spans.append((a,s))
            elif x.stack:return None
            elif H.ACTIVE.sram_alias(a,s):
                lo=(a-0x22000000)//32;hi=(a+s-1-0x22000000)//32
                spans.append((0x20000000+lo,hi-lo+1))
            elif (0x40000000<=a and a+s<=0x60000000) or (0xe0000000<=a and a+s<=0xe0100000) or H.ACTIVE.flash_span(a,s):pass
            else:return None
        return frozenset(spans)

class SymbolicLiveness(Liveness):
    def __init__(self,fs,g=None):
        super().__init__(fs,g);self.summaries=Summaries(fs,self.g)
        self.stats['symbolic_summary_functions']=sum(p is not None for p in self.summaries.plans.values())
        self.stats['symbolic_write_summary_functions']=sum(any(x.kind=='store' for x in p.accesses) for p in self.summaries.plans.values() if p is not None)
    def split_call(self,n,st):
        if getattr(M._D6_MEMORY,'relative_stack',False):
            from stack_relative_memory import has_relative
            if has_relative(st):
                # Absolute-only footprint cannot establish disjointness from
                # unknown physical stack addresses. Retain all facts.
                self.stats['relative_summary_fallbacks']+=1
                return st,{},None
        spans=self.summaries.instantiate(n,st,M._D6_MEMORY)
        if spans is None:
            self.stats['symbolic_fallbacks']+=1
            child,preserved=super().split(n,st);return child,preserved,None
        self.stats['symbolic_instantiations']+=1
        use={k:v for k,v in st.mem.items() if any(G.overlap(k,s) for s in spans)}
        saved={k:v for k,v in st.mem.items() if k not in use}
        self.stats['call_memory_values_excluded']+=len(saved)
        if not saved:return st,{},spans
        return M.State(st.p,st.b,dict(st.regs),use,st.nv,st.fx,st.flags),saved,spans
    def restore(self,exit_mem,saved,spans):
        if spans is None:return {**saved,**exit_mem}
        # A generalized child may contain effects from other input addresses.
        # Apply only effects overlapping this invocation's proven footprint.
        out={**saved,**{k:v for k,v in exit_mem.items() if any(G.overlap(k,s) for s in spans) and not any(G.overlap(k,b) for b in saved)}}
        model=M._D6_MEMORY
        if len(out)>model.max_slots:
            keep=sorted(out,key=lambda k:(k not in model.slots,k))[:model.max_slots]
            out={k:out[k] for k in keep}
        return out
