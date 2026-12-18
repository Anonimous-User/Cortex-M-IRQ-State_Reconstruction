"""Demand-driven def/use and memory-dependence primitives for captured Thumb CFGs.
Not the production IRQ evaluator. Singleton proofs on recovered paths only.
"""
import argparse, collections, json, pathlib, time, sys
import irq_analysis_core as M
from capture_replay import load_capture

U = None
MASK = 0xffffffff
LOAD = {'ldr':4,'ldrb':1,'ldrh':2,'ldrsb':1,'ldrsh':2}
STORE = {'str':4,'strb':1,'strh':2}
UNARY = {'rbit','clz','uxtb','uxth','sxtb','sxth','mvn'}
SCALAR = set(M.BINOPS)|UNARY|{'mov','movs','movw','movt'}
PASS = {'cmp','cmn','tst','teq','nop','dmb','dsb','isb','cpsid','cpsie','cbz','cbnz','b','bx'} | M.ITSET | {'b'+c for c in M.CONDS}
ABI_CLOBBER = set(M.CALL_CLOBBERED)
ALL = set(range(16))

def join(xs):
    xs=list(xs)
    return xs[0] if xs and all(x==xs[0] for x in xs) else U

def add(a,b):
    if isinstance(a,int) and isinstance(b,int): return (a+b)&MASK
    if isinstance(a,tuple) and isinstance(b,int): return (a[0],a[1]+M._s32(b))
    if isinstance(b,tuple) and isinstance(a,int): return add(b,a)
    return U

def unary(m,a):
    if not isinstance(a,int): return U
    if m=='rbit': return int(f'{a:032b}'[::-1],2)
    if m=='clz': return 32-a.bit_length()
    if m=='mvn': return ~a&MASK
    return M._expr_const(m,a)

def binary(m,a,b,regshift=False):
    base=M._binbase(m)
    if base=='add': return add(a,b)
    if base=='sub' and isinstance(b,int): return add(a,-b&MASK)
    if not isinstance(a,int) or not isinstance(b,int): return U
    if regshift and base in ('lsl','lsr','asr'): b &= 255
    return M._binop(m,a,b)

def operand(o, read):
    if o[0] in ('imm','lit'): return o[1]&MASK
    if o[0]=='reg': return read(o[1])
    if o[0]=='shifted' and o[2] in ('lsl','lsr','asr'): return binary(o[2],read(o[1]),o[3])
    return U

def address(o,read):
    if o[0]=='mem': return add(read(o[1]),o[2]&MASK)
    if o[0]=='memwb': return add(read(o[1]),(o[2] if o[3]=='pre' else 0)&MASK)
    if o[0]=='memx':
        v=read(o[2]); return add(read(o[1]),(v<<o[3])&MASK) if isinstance(v,int) else U
    return U

def scalar(i,read):
    m,o=i.mn,i.ops
    if m in ('mov','movs','movw') and len(o)==2: return operand(o[1],read)
    if m=='movt' and len(o)==2:
        a,b=operand(o[0],read),operand(o[1],read)
        return ((a&0xffff)|((b&0xffff)<<16)) if isinstance(a,int) and isinstance(b,int) else U
    if m in UNARY and len(o)==2: return unary(m,operand(o[1],read))
    if m in M.BINOPS and len(o) in (2,3):
        return binary(m,operand(o[-2],read),operand(o[-1],read),o[-1][0]=='reg')
    return U

def supported(i):
    m,o=i.mn,i.ops
    if i.is_call: return bool(i.callee and len(o)==1 and o[0][0]=='target')
    if m in SCALAR: return (len(o) in ((2,3) if m in M.BINOPS else (2,)) and o[0][0]=='reg' and o[0][1]!=15 and all(x[0] in ('reg','imm','lit','shifted') for x in o[1:]))
    if m in LOAD|STORE: return len(o)==2 and o[0][0]=='reg' and o[0][1]!=15 and o[1][0] in ('mem','memx','memwb','lit') and (o[1][0]!='lit' or m=='ldr')
    if m in ('push','pop'): return len(o)==1 and o[0][0]=='reglist' and 13 not in o[0][1] and (m!='push' or 15 not in o[0][1])
    return m in PASS

def defs(i):
    if not supported(i): return ALL
    if i.is_call: return ABI_CLOBBER
    m,o=i.mn,i.ops
    if m in ('push','pop'): return {13}|(set(o[0][1]) if m=='pop' else set())
    out={o[0][1]} if m in SCALAR or m in LOAD else set()
    if m in LOAD|STORE and o[1][0]=='memwb': out.add(o[1][1])
    return out

class Graph:
    def __init__(self,funcs,max_work=100000):
        self.work=0;self.max_work=max_work
        self.funcs=funcs; self.pred={}; self.reach={}; self.complete={}; self.returns={}; self.visits=set();self.edges=set();self.controls=set();self.reasons=collections.Counter();self.memo={};self.active=set(); self.chain=[]
        for n,f in funcs.items():
            reach=set(); todo=[f.entry]; p=collections.defaultdict(set); complete=True; rets=[]
            while todo:
                ea=todo.pop()
                if ea in reach: continue
                if ea not in f.insns: complete=False;continue
                reach.add(ea); i=f.insns[ea]
                if i.unresolved_exit:complete=False
                if i.is_return and not i.is_call and not i.cond: rets.append(ea)
                if i.is_return and (i.is_call or i.cond):complete=False
                if not i.succs and ea not in rets:complete=False
                for s in i.succs:p[s].add(ea);todo.append(s)
            self.pred[n]=p;self.reach[n]=reach;self.complete[n]=complete;self.returns[n]=rets
    def fail(self,why):self.reasons[why]+=1;return U
    def run(self,k,fn):
        if self.chain:self.edges.add((self.chain[-1],k))
        if k in self.memo:return self.memo[k]
        if k in self.active:return self.fail('cyclic value dependence')
        if len(self.memo)>20000 or len(self.chain)>150:return self.fail('query budget')
        self.active.add(k);self.chain.append(k)
        try:v=fn();self.memo[k]=v;return v
        finally:self.chain.pop();self.active.remove(k)
    def before(self,c,ea,reg):
        return self.run(('reg',c,ea,reg),lambda:self.reaching(c,ea,reg,None))
    def mem(self,c,ea,loc,size):
        if loc is U:return self.fail('unknown load address')
        return self.run(('mem',c,ea,loc,size),lambda:self.reaching(c,ea,loc,size))
    def entering(self,c,key,size):
        n=c[-1][0]
        if size is None and key==13:return (c,0)
        if len(c)==1:return self.fail('external entry value')
        parent=c[:-1]; call=c[-1][1]
        if size is None:
            if key>=14:return self.fail('special entry register')
            return self.before(parent,call,key)
        if isinstance(key,tuple) and key[0]==c:return self.fail('uninitialized local stack')
        return self.mem(parent,call,key,size)
    def reaching(self,c,ea,key,size):
        n=c[-1][0]; f=self.funcs[n]
        if ea not in self.reach[n]:return self.fail('not in recovered CFG')
        pending=[ea];seen=set(); vals=[]
        while pending:
            self.work+=1
            if self.work>self.max_work:return self.fail('predecessor traversal budget')
            at=pending.pop()
            if at in seen:continue
            seen.add(at)
            if at==f.entry:vals.append(self.entering(c,key,size))
            for p in self.pred[n][at]:
                i=f.insns[p];self.visits.add((c,p))
                if len(i.succs)>1 or i.cond:self.controls.add((c,p))
                if size is None:
                    if key in defs(i):
                        vals.append(self.reg_after(c,i,key))
                        if i.cond:pending.append(p)
                    else:pending.append(p)
                else:
                    effect,val=self.mem_after(c,i,key,size)
                    if effect:vals.append(val)
                    if not effect or i.cond:pending.append(p)
        return join(vals)
    def mark(self,c,i,kind,key):
        if self.chain:self.edges.add((self.chain[-1],('definition',c,i.ea,kind,key)))
    def callee(self,c,i):
        if not supported(i) or not i.callee or i.callee not in self.funcs or i.callee in {x[0] for x in c} or len(c)>=8:return None
        if not self.complete[i.callee] or not self.returns[i.callee]:return None
        return c+((i.callee,i.ea),)
    def reg_after(self,c,i,r):
        self.mark(c,i,'reg',r)
        return self.run(('regdef',c,i.ea,r),lambda:self._reg_after(c,i,r))
    def _reg_after(self,c,i,r):
        if not supported(i):return self.fail('unsupported definition '+i.mn)
        m,o=i.mn,i.ops; read=lambda r:self.before(c,i.ea,r)
        if i.is_call:
            child=self.callee(c,i)
            if child is None or r==14:return self.fail('unresolved call register effect')
            return join(self.exit_reg(child,e,r) for e in self.returns[i.callee])
        if m in ('push','pop'):
            if r==13:return add(read(13),(4*len(o[0][1])*(1 if m=='pop' else -1))&MASK)
            return self.mem(c,i.ea,add(read(13),4*sorted(o[0][1]).index(r)),4)
        if m in LOAD|STORE and o[1][0]=='memwb' and r==o[1][1]:
            if m in LOAD and o[0][1]==r:return self.fail('overlapping writeback')
            return add(read(r),o[1][2]&MASK)
        if m in LOAD:
            if o[1][0]=='lit':return o[1][1]&MASK
            v=self.mem(c,i.ea,address(o[1],read),LOAD[m])
            if m in ('ldrsb','ldrsh'):return unary('sxtb' if m=='ldrsb' else 'sxth',v)
            return v
        if m in SCALAR:return scalar(i,read)
        return self.fail('unmodeled register definition')
    def exit_reg(self,c,e,r):
        i=self.funcs[c[-1][0]].insns[e]
        return self.reg_after(c,i,r) if r in defs(i) else self.before(c,e,r)
    def relation(self,a,sz,b,bsz):
        if a is U or b is U:return 'maybe'
        if isinstance(a,int) and isinstance(b,int):
            if a+sz>1<<32 or b+bsz>1<<32:return 'maybe'
            x,y=a,b
        elif isinstance(a,tuple) and isinstance(b,tuple) and a[0]==b[0]:x,y=a[1],b[1]
        elif isinstance(a,tuple) or isinstance(b,tuple):return 'disjoint' # distinct ABI frames/static objects assumption
        else:return 'maybe'
        if x==y and sz==bsz:return 'equal'
        return 'overlap' if x<y+bsz and y<x+sz else 'disjoint'
    def mem_after(self,c,i,loc,size):
        m,o=i.mn,i.ops;read=lambda r:self.before(c,i.ea,r)
        if i.is_call:
            child=self.callee(c,i)
            self.mark(c,i,'call-memory',loc)
            if child is None:return True,self.fail('unresolved call memory effect')
            vals=[]
            for e in self.returns[i.callee]:
                ret=self.funcs[i.callee].insns[e]
                eff,v=self.mem_after(child,ret,loc,size)
                vals.append(v if eff else self.mem(child,e,loc,size))
            return True,join(vals)
        if not supported(i):self.mark(c,i,'unknown-memory',loc);return True,self.fail('unsupported possible memory effect '+m)
        writes=[]
        if m in STORE:writes=[(address(o[1],read),STORE[m],o[0][1])]
        elif m=='push':
            sp=add(read(13),(-4*len(o[0][1]))&MASK)
            writes=[(add(sp,4*j),4,r) for j,r in enumerate(sorted(o[0][1]))]
        for a,sz,r in writes:
            rel=self.relation(a,sz,loc,size)
            if rel=='disjoint':continue
            self.mark(c,i,'mem',loc)
            if rel!='equal':return True,self.fail('unresolved or overlapping store alias')
            v=read(r)
            if sz<4:v=v&((1<<(8*sz))-1) if isinstance(v,int) else U
            return True,v
        return False,U
    def query_store(self,c,ea):
        if not c or c[0][1] is not None:raise ValueError('invalid root context')
        for j in range(1,len(c)):
            parent=self.funcs[c[j-1][0]]; name,site=c[j]
            call=parent.insns.get(site)
            if call is None or site not in self.reach[parent.name] or not supported(call) or not call.is_call or call.callee!=name or call.is_return:
                raise ValueError('invalid direct callsite context')
        if ea not in self.reach[c[-1][0]]:raise ValueError('store not in recovered CFG')
        i=self.funcs[c[-1][0]].insns[ea]
        if i.mn not in STORE or not supported(i):raise ValueError('not supported scalar store')
        return address(i.ops[1],lambda r:self.before(c,ea,r))

def reset_prefix(f,max_steps=20000):
    """Bounded exact control-flow replay of input-independent reset prefix.
    Unknown load data is allowed only if it never controls a branch/address.
    No instruction addresses or section bounds are supplied to this routine.
    """
    regs={}; stores=collections.defaultdict(list); visited=set(); ea=f.entry; cmp=None
    for step in range(max_steps):
        i=f.insns[ea];m,o=i.mn,i.ops;visited.add(ea);read=regs.get
        if i.is_call and (i.cond or i.unresolved_exit or not supported(i)):raise ValueError('unresolved/predicated first call')
        if i.is_call:return dict(steps=step,first_call=hex(ea),visited=len(visited),stores={hex(k):{'min':hex(min(v)),'end_exclusive':hex(max(v)+4),'count':len(v),'distinct':len(set(v)),'contiguous_words':set(v)==set(range(min(v),max(v)+1,4))} for k,v in stores.items()})
        if i.cond or i.unresolved_exit or not supported(i):raise ValueError(f'unsupported reset prefix {ea:x} {m}')
        if m in SCALAR:regs[o[0][1]]=scalar(i,read);cmp=None
        elif m in LOAD:
            regs[o[0][1]]=o[1][1] if o[1][0]=='lit' else U
            if o[1][0]=='memwb':raise ValueError('unsupported reset load writeback')
        elif m=='str':
            a=address(o[1],read)
            if not isinstance(a,int) or a%4 or a>MASK-3:raise ValueError('unknown/unaligned/wrapping store')
            # This restricted reset proof ignores stored contents only if known SRAM.
            if not 0x20000000<=a<=0x3ffffffc:raise ValueError('not SRAM region')
            stores[ea].append(a)
            if o[1][0]=='memwb':regs[o[1][1]]=add(read(o[1][1]),o[1][2]&MASK)
        elif m=='cmp':
            a,b=map(lambda x:operand(x,read),o)
            if not isinstance(a,int) or not isinstance(b,int):raise ValueError('unknown comparison')
            cmp=(a,b)
        elif m in ('bcc','blo'):
            if cmp is None or len(i.succs)!=2 or o[0][0]!='target' or o[0][1] not in i.succs:raise ValueError('unknown branch')
            target=o[0][1];ea=target if cmp[0]<cmp[1] else next(s for s in i.succs if s!=target);continue
        elif m=='b':
            if len(o)!=1 or o[0][0]!='target' or i.succs!=[o[0][1]]:raise ValueError('unresolved direct reset branch')
        else:raise ValueError('unsupported reset instruction '+m)
        if len(i.succs)!=1:raise ValueError('non-single successor')
        ea=i.succs[0]
    raise ValueError('reset prefix step budget exhausted')

def outvalue(v):return hex(v) if isinstance(v,int) else repr(v) if v is not None else 'unknown'

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('capture');p.add_argument('--out',required=True);p.add_argument('--function',help='root function for a custom store query');p.add_argument('--store',type=lambda x:int(x,0));p.add_argument('--callsite',action='append',default=[],help='CALLEE:0xCALL_ADDRESS, repeat in call-chain order');p.add_argument('--skip-reset',action='store_true');a=p.parse_args();d,fs=load_capture(a.capture);t=time.monotonic();g=Graph(fs)
    result={'firmware':d['input'],'functions':len(fs),'instructions':sum(len(f.insns) for f in fs.values()),'scope':'experimental singleton queries on recovered CFG; explicit callsite context, ABI-disjoint frames; not a whole-firmware IRQ result','reset_prefix':None if a.skip_reset else reset_prefix(fs[d['reset_name']]),'queries':[]}
    if a.function is not None or a.store is not None or a.callsite:
        if a.function is None or a.store is None:p.error('--function and --store are required together')
        c=((a.function,None),)+tuple((name,int(site,0)) for name,site in (v.rsplit(':',1) for v in a.callsite))
        queries=[(c,a.store)]
    elif 'Drone' in d['input']:queries=[((('HAL_RCC_OscConfig',None),),0x8001d28),((('HAL_RCC_OscConfig',None),),0x8001d6a)]
    elif 'Robot' in d['input']:queries=[((('MX_I2C1_Init',None),),0x8005220),((('MX_I2C1_Init',None),('HAL_I2C_Init',0x8005256)),0x8001afa)]
    else:raise ValueError('use Graph API for other targets')
    for c,ea in queries:
        g=Graph(fs);v=g.query_store(c,ea)
        defs_nodes={b for _,b in g.edges if b[0]=='definition'}
        result['queries'].append(dict(context=c,address=hex(ea),destination=outvalue(v),visited_instructions=len(g.visits),definition_nodes=len(defs_nodes),distinct_definition_instructions=len({(b[1],b[2]) for b in defs_nodes}),graph_edges=len(g.edges),branch_sites_considered=len(g.controls),unknown_reasons=dict(g.reasons),definitions=[{'function':b[1][-1][0],'address':hex(b[2]),'kind':b[3],'target':str(b[4])} for b in sorted(defs_nodes,key=repr)],edges=[[repr(x),repr(y)] for x,y in sorted(g.edges,key=repr)]))
    result['seconds_excluding_capture_load']=time.monotonic()-t
    pathlib.Path(a.out).write_text(json.dumps(result,indent=2));print(json.dumps({**result,'queries':[{k:v for k,v in q.items() if k not in ('definitions','edges')} for q in result['queries']]},indent=2))
if __name__=='__main__':main()
