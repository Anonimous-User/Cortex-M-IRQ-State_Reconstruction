"""Must-proven local frame access classification.
Only literal offsets, same entry-relative coordinates on all recovered paths;
valid SRAM stack, ordinary AAPCS calls and synchronous execution assumed.
No data-value inference, no injection of addresses or restored SP.
"""
from collections import Counter,deque
import irq_analysis_core as M
import dependency_graph as G
import dependency_primitives as P

LIMIT=4096

def offset_add(a,b):
    if a is None or not isinstance(b,int):return None
    x=a+b
    return x if -LIMIT<=x<=0 else None

def screen(f,fs):
    before={f.entry:(None,)*13+(0,None,None)};q=deque([f.entry])
    while q:
        e=q.popleft()
        if e not in f.insns:continue
        i=f.insns[e];a=before[e];v=list(a);m,o=i.mn,i.ops
        role,_,writes=G.classify(i)
        for r in writes:
            if type(r)==int:v[r]=None
        # Known resolved ordinary calls preserve callee-saved regs and SP under AAPCS.
        if i.is_call:
            if i.unresolved_exit or i.callee not in fs or not P.supported(i):v=[None]*16
        elif role=='opaque':v=[None]*16
        elif m=='msr' and any(x[0]=='special' and x[1] in ('MSP','PSP','CONTROL') for x in o):v=[None]*16
        elif role in ('push','pop') and P.supported(i):
            v[13]=offset_add(a[13],(1 if m=='pop' else -1)*4*len(o[0][1]))
        elif role=='scalar':
            if m in ('mov','movs') and len(o)==2 and o[1][0]=='reg':v[o[0][1]]=a[o[1][1]]
            elif M._binbase(m) in ('add','sub') and len(o) in (2,3) and o[-2][0]=='reg' and o[-1][0]=='imm' and 0<=o[-1][1]<=LIMIT:
                v[o[0][1]]=offset_add(a[o[-2][1]],o[-1][1]*(1 if M._binbase(m)=='add' else -1))
        # deliberately do not recover writeback or loaded pointers
        if i.cond:v=[x if x==y else None for x,y in zip(a,v)]
        for s in i.succs:
            if s not in f.insns:continue
            old=before.get(s);new=tuple(v) if old is None else tuple(x if x==y else None for x,y in zip(old,v))
            if new!=old:before[s]=new;q.append(s)
    proof={}
    for e,a in before.items():
        if e not in f.insns or a[13] is None:continue
        i=f.insns[e];m,o=i.mn,i.ops;role,_,_=G.classify(i)
        if role=='store' and len(o)==2 and o[1][0]=='mem' and a[o[1][1]] is not None:
            off=a[o[1][1]]+o[1][2];width=P.STORE[m]
            if a[13]<=off and -LIMIT<=off and off+width<=0:proof[e]=(o[1][1],o[1][2],width,off,m)
        elif role=='push' and o[0][1]:
            width=4*len(o[0][1]);off=a[13]-width
            if -LIMIT<=off and off+width<=0:proof[e]=(13,-width,width,off,m)
    return proof

class StackPolicy:
    def __init__(self,fs,lo,hi):
        self.proofs={n:screen(f,fs) for n,f in fs.items()};self.lo=lo;self.hi=hi;self.hits=Counter()
    def allows(self,ins,st,ctx):
        if not ctx.absolute:return False
        p=self.proofs.get(ctx.func_name,{}).get(ins.ea)
        if p is None or ins.mn!=p[-1]:return False
        r,delta,width,off,m=p
        # Do not override a contradictory known address (including a finite set).
        sp=M._const_members(st.regs.get(13,M.VALUE_TOP))
        if sp is not None and any(not self.lo<=v<=self.hi for v in sp):return False
        vals=M._const_members(st.regs.get(r,M.VALUE_TOP))
        if vals is not None and any(not self.lo<=v+delta<=self.hi-width for v in vals):return False
        return True
    def record(self,ctx,ea):self.hits[(ctx.func_name,ea)]+=1
