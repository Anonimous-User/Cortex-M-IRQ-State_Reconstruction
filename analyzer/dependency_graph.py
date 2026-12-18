"""Upfront dependence graph. Consumer -> possible producer.
Context-insensitive structural graph; NOT a production pruning policy or value proof.
"""
import argparse, collections, gzip, json, pathlib, time, hashlib
import dependency_primitives as P
import instruction_effects as E
import irq_analysis_core as M
from capture_replay import load_capture
REGS=tuple(range(16)); FLAGS='flags'; MEM='mem'; FIELDS=REGS+(FLAGS,MEM)
FLAG_OPS={'cmp','cmn','tst','teq','movs','adds','subs','orrs','ands','eors','lsls','lsrs','asrs','bics'}
BRANCH={'b'+c for c in M.CONDS}|{'b','bx','cbz','cbnz'}
LOAD=P.LOAD; STORE=P.STORE

def regs(ops):
    out=set()
    for o in ops:
        if o[0] in ('reg','mem','memwb','shifted','regwb'):out.add(o[1])
        elif o[0]=='memx':out.update(o[1:3])
        elif o[0]=='reglist':out.update(o[1])
    return out

def opaque():return 'opaque',set(FIELDS),set(FIELDS)

def classify(i):
    m,o=i.mn,i.ops
    if i.unresolved_exit:return opaque()
    if i.is_call:return 'call',set(FIELDS),set(M.CALL_CLOBBERED)|{FLAGS,MEM}
    if m=='mrs' and len(o)==2 and o[0][0]=='reg' and o[0][1]<15 and o[1][0]=='special':return 'maskread',set(),{o[0][1]}
    if m=='msr' and len(o)==2 and o[0][0]=='special' and o[1][0]=='reg' and o[0][1] in ('PRIMASK','BASEPRI','BASEPRI_MAX'):return 'maskwrite',regs(o),set()
    effect=E.footprint(i)
    if effect is not None:return effect
    if not P.supported(i) or (15 in regs(o) and not (m=='pop' and i.is_return)):return opaque()
    if m in P.SCALAR:
        if any(x[0]=='shifted' and x[2] not in ('lsl','lsr','asr') for x in o):return opaque()
        if m=='movt' and o[1][0]!='imm':return opaque()
        read=regs(o if m=='movt' or m in M.BINOPS and len(o)==2 else o[1:]);write={o[0][1]}
        if m in FLAG_OPS:write.add(FLAGS);read.add(FLAGS)
        return 'scalar',read,write
    if m in LOAD:
        read=regs(o[1:]);write={o[0][1]}
        if o[1][0]!='lit':read.add(MEM)
        if o[1][0]=='memwb':
            if o[0][1]==o[1][1]:return opaque()
            write.add(o[1][1])
        return 'load',read,write
    if m in STORE:
        write={MEM}
        if o[1][0]=='memwb':write.add(o[1][1])
        return 'store',regs(o)|{MEM},write
    if m=='push':return 'push',regs(o)|{13,MEM},{13,MEM}
    if m=='pop':return 'pop',{13,MEM},set(o[0][1])|{13}
    if m in ('cmp','cmn','tst','teq'):return 'compare',regs(o)|{FLAGS},{FLAGS}
    if m in ('cpsid','cpsie'):return 'maskwrite',set(),set()
    if m in BRANCH:return 'branch',regs(o)|({FLAGS} if m not in ('b','bx','cbz','cbnz') else set()),set()
    if m in M.ITSET:return 'predicate',{FLAGS},set()
    if m in ('nop','dmb','dsb','isb'):return 'pass',set(),set()
    return opaque()

def blocks(f):
    reach=set(); todo=[f.entry]
    while todo:
        e=todo.pop()
        if e in reach or e not in f.insns:continue
        reach.add(e);todo.extend(f.insns[e].succs)
    pred={e:[] for e in reach}
    for e in sorted(reach):
        for s in f.insns[e].succs:
            if s in pred:pred[s].append(e)
    leaders={f.entry}&reach
    for e in reach:
        i=f.insns[e];s=[x for x in i.succs if x in reach]
        if len(pred[e])!=1:leaders.add(e)
        if len(s)!=1 or i.is_call or i.is_return or i.unresolved_exit:leaders.update(s)
    out={};owner={}
    for e in sorted(leaders):
        seq=[];cur=e
        while cur not in owner:
            seq.append(cur);owner[cur]=e
            s=[x for x in f.insns[cur].succs if x in reach]
            if len(s)!=1 or s[0] in leaders or s[0] in owner:break
            cur=s[0]
        out[e]=seq
    assert set(owner)==reach
    return out,owner,{e:sorted({owner[s] for s in f.insns[seq[-1]].succs if s in owner}) for e,seq in out.items()}

def ordinary_sram(span):
    import hardware_profiles as H
    return span is not None and H.ACTIVE.graph_sram(*span)

def scalar_span(i,role,read):
    if role not in ('load','store') or i.ops[1][0]=='lit':return None
    try:x=P.address(i.ops[1],read)
    except (IndexError,ValueError,TypeError,KeyError):return None
    size=(LOAD if role=='load' else STORE)[i.mn]
    return (x,size) if type(x)==int and 0<=x<=2**32-size else None

def constant_addresses(f,bs,succ,roles,slots=frozenset()):
    """Must-constant prepass: unknown entry, all CFG edges. Sparse exact local
    SRAM facts only at selected slots. Calls, unsupported operations and
    non-SRAM/unknown stores clear memory. No general or cross-frame reads.
    The model excludes asynchronous/DMA effects and physical remapping.
    """
    if not bs:return {},0
    entry={f.entry:((None,)*16,{})};q=collections.deque([f.entry]);queued={f.entry};before={};iters=0
    def memjoin(a,b):return {k:v for k,v in a.items() if k in b and b[k]==v}
    while q:
        b=q.popleft();queued.remove(b);a,mem=entry[b];mem=dict(mem)
        for e in bs[b]:
            i=f.insns[e];role,_,writes=roles[e];before[e]=a;v=list(a);read=a.__getitem__;oldmem=mem.copy() if i.cond else None
            span=scalar_span(i,role,read)
            for r in writes:
                if isinstance(r,int):v[r]=None
            if role=='scalar':
                try:v[i.ops[0][1]]=P.scalar(i,read)
                except (ValueError,IndexError,TypeError,KeyError):pass
            elif role=='arith':
                for r in writes:
                    if type(r)==int:v[r]=E.evaluate(i,r,read)
            elif role=='load':
                if i.ops[1][0]=='lit':v[i.ops[0][1]]=i.ops[1][1]&P.MASK
                elif span in mem:
                    val=mem[span]
                    if i.mn in ('ldrsb','ldrsh'):val=P.unary('sxtb' if i.mn=='ldrsb' else 'sxth',val)
                    v[i.ops[0][1]]=val
            if role=='store':
                if not ordinary_sram(span):mem.clear()
                else:
                    mem={k:v for k,v in mem.items() if not overlap(k,span)}
                    value=read(i.ops[0][1])
                    if span in slots and type(value)==int:mem[span]=value&((1<<(8*span[1]))-1)
            elif role in ('call','opaque','push','memory_write'):mem.clear()
            if role in ('load','store') and i.ops[1][0]=='memwb':
                o=i.ops[1];v[o[1]]=P.add(read(o[1]),o[2]&P.MASK)
            if i.cond:
                v=[x if x==y else None for x,y in zip(a,v)];mem=memjoin(mem,oldmem)
            a=tuple(v)
        iters+=1
        for s in succ[b]:
            old=entry.get(s);new=(a,mem.copy()) if old is None else (tuple(x if x==y else None for x,y in zip(old[0],a)),memjoin(old[1],mem))
            if new!=old:
                entry[s]=new
                if s not in queued:q.append(s);queued.add(s)
    facts={}
    for e,a in before.items():
        span=scalar_span(f.insns[e],roles[e][0],a.__getitem__)
        if span is not None:facts[e]=span
    return facts,iters

def iterate_addresses(f,bs,succ,roles,round_limit=4):
    facts,iters=constant_addresses(f,bs,succ,roles);initial=dict(facts);slots=set();rounds=1
    for _ in range(round_limit-1):
        newslots=slots|{span for span in facts.values() if ordinary_sram(span)}
        if newslots==slots:break
        slots=newslots;new,count=constant_addresses(f,bs,succ,roles,slots);iters+=count;rounds+=1
        # Additional tracking should not contradict an earlier must fact.
        # Fail closed rather than retaining inconsistent information.
        if any(new.get(e)!=span for e,span in facts.items()):return initial,iters,rounds,0
        same=new==facts;facts=new
        if same:break
    return facts,iters,rounds,len(facts)-len(initial)

def control_dependencies(bs,succ,f):
    """Postdominator control edges on recovered blocks; synthetic exits for
    closed SCCs. All branch predicates separately retained for reporting."""
    if not bs:return {}
    ex=-1;nodes=sorted(bs);idx={n:i for i,n in enumerate(nodes+[ex])};bit=lambda n:1<<idx[n]
    s={n:list(succ[n]) for n in nodes}
    for n in nodes:
        last=f.insns[bs[n][-1]]
        if not s[n] or last.unresolved_exit or last.is_return:s[n].append(ex)
    rp=collections.defaultdict(set)
    for n,ss in s.items():
        for t in ss:rp[t].add(n)
    can={ex};q=[ex]
    while q:
        for p in rp[q.pop()]:
            if p not in can:can.add(p);q.append(p)
    for n in nodes:
        if n not in can:s[n].append(ex)
    full=(1<<len(idx))-1;pd={n:full for n in nodes};pd[ex]=bit(ex);changed=True
    while changed:
        changed=False
        for n in reversed(nodes):
            v=full
            for t in s[n]:v&=pd[t]
            v|=bit(n)
            if v!=pd[n]:pd[n]=v;changed=True
    ip={n:max((t for t in idx if t!=n and pd[n]&bit(t)),key=lambda t:pd[t].bit_count()) for n in nodes}
    out=collections.defaultdict(set)
    for n in nodes:
        if len(s[n])<2:continue
        for t in s[n]:
            if pd[n]&bit(t):continue
            while t!=ip[n] and t!=ex:out[t].add(bs[n][-1]);t=ip[t]
    return out

def overlap(a,b):return a[0]<b[0]+b[1] and b[0]<a[0]+a[1]
def covers(a,b):return a[0]<=b[0] and a[0]+a[1]>=b[0]+b[1]

class Upfront:
    def __init__(self,funcs):
        self.funcs=funcs;self.nodes=[];self.deps=[];self.ids={};self.info={};self.seeds=set();self.address_seeds={};self.load_queries={};self.memflow={};self.calls=[];self.stats=collections.Counter();self.phase_times={}
    def node(self,n,e,k,field=''):
        key=(n,e,k,field)
        if key not in self.ids:self.ids[key]=len(self.nodes);self.nodes.append(key);self.deps.append(set())
        return self.ids[key]
    def add(self,a,*b):self.deps[a].update(b)
    def formal(self,n,k,r):return self.node(n,self.funcs[n].entry,k,r)
    def prep(self):
        t=time.monotonic()
        for n,f in self.funcs.items():
            bs,owner,succ=blocks(f);roles={e:classify(f.insns[e]) for e in owner};facts,iters,rounds,added=iterate_addresses(f,bs,succ,roles);controls=control_dependencies(bs,succ,f)
            self.info[n]=dict(blocks=bs,owner=owner,succ=succ,roles=roles,facts=facts,controls=controls,before={})
            self.stats.update(blocks=len(bs),instructions=len(owner),unreachable_inside_function=len(f.insns)-len(owner),constant_iterations=iters,address_rounds=rounds,additional_sparse_addresses=added,absolute_loads=sum(roles[e][0]=='load' for e in facts),absolute_stores=sum(roles[e][0]=='store' for e in facts),opaque=sum(x[0]=='opaque' for x in roles.values()))
        self.phase_times['cfg_constants_control']=time.monotonic()-t
    def build(self):
        self.prep();t=time.monotonic()
        for n,f in self.funcs.items():
            d=self.info[n];bs=d['blocks'];roles=d['roles'];facts=d['facts']
            ins={r:self.formal(n,'formal_in',r) for r in FIELDS};outs={r:self.formal(n,'formal_out',r) for r in FIELDS}
            for r in FIELDS:self.add(ins[r],self.node(n,f.entry,'external_input',r))
            for b,seq in bs.items():
                cur={r:self.node(n,b,'block_in',r) for r in FIELDS}
                if b==f.entry:
                    for r in FIELDS:self.add(cur[r],ins[r])
                self.memflow[cur[MEM]]=('phi',None,None)
                for e in seq:
                    i=f.insns[e];role,reads,writes=roles[e];d['before'][e]=cur.copy();prev=cur.copy();ctrl=self.node(n,e,'control')
                    if role in ('branch','predicate','opaque'):self.add(ctrl,*(prev[r] for r in reads))
                    if i.cond:self.add(ctrl,prev[FLAGS]);self.seeds.add(ctrl)
                    if len(i.succs)>1 or role in ('branch','predicate','opaque') or i.unresolved_exit:self.seeds.add(ctrl)
                    for ce in d['controls'].get(b,()):self.add(ctrl,self.node(n,ce,'control'))
                    addr=data=None
                    if role in ('load','store') and i.ops[1][0]!='lit':
                        addr=self.node(n,e,'address');self.add(addr,ctrl,*(prev[r] for r in regs(i.ops[1:])))
                    if role=='store':
                        self.address_seeds[n,e]=addr;self.seeds.add(addr);data=self.node(n,e,'store_value');self.add(data,ctrl,prev[i.ops[0][1]])
                        fact=facts.get(e)
                        if fact is None or overlap(fact,(M.SCS_LO,M.SCS_HI-M.SCS_LO+1)):self.seeds.add(data)
                    if role in ('maskwrite','opaque','push','memory_write'):
                        node=self.node(n,e,role+'_effect');self.add(node,ctrl,*(prev[r] for r in reads));self.seeds.add(node)
                    if role=='call':
                        good=P.supported(i) and i.callee in self.info and bool(self.info[i.callee]['blocks']) and i.callee not in M.CONFIG['mask_neutral']
                        site=self.node(n,e,'call_effect');self.add(site,ctrl,*(prev[r] for r in range(4)));self.seeds.add(site) # existing call-frame escape check
                        if good:
                            self.calls.append((n,e,i.callee))
                            for r in FIELDS:
                                actual=self.node(n,e,'actual_in',r);self.add(actual,prev[r],ctrl);self.add(self.formal(i.callee,'formal_in',r),actual)
                        else:self.add(site,*prev.values())
                        for r in writes:
                            v=self.node(n,e,'def',r);cur[r]=v;self.add(v,site)
                            if good:self.add(v,self.formal(i.callee,'formal_out',r))
                            else:self.add(v,*prev.values())
                            if r==MEM:self.add(v,prev[MEM]);self.memflow[v]=('barrier',None,None)
                            if i.cond:self.add(v,prev[r])
                    else:
                        for r in writes:
                            v=self.node(n,e,'def',r);cur[r]=v;self.add(v,ctrl)
                            if role=='store' and r==MEM:
                                self.add(v,prev[MEM],addr,data);self.memflow[v]=('store',prev[MEM],(facts.get(e),i.cond,addr,data))
                            elif role=='load' and r==i.ops[0][1] and addr is not None:
                                self.add(v,addr,prev[MEM]);self.load_queries[v]=(prev[MEM],facts.get(e))
                            elif (role=='load' and r!=i.ops[0][1]) or (role=='store' and r!=MEM):self.add(v,*(prev[x] for x in regs(i.ops[1:])))
                            elif role=='maskread':self.add(v,self.node(n,e,'architectural_input',i.ops[1][1]))
                            else:self.add(v,*(prev[x] for x in reads))
                            if r==MEM and v not in self.memflow:self.memflow[v]=('barrier',None,None)
                            if i.cond:self.add(v,prev[r])
                    if i.is_return:
                        for r in FIELDS:self.add(outs[r],cur[r],ctrl)
                    if i.unresolved_exit or not i.succs and not i.is_return:
                        for r in FIELDS:self.add(outs[r],prev[r],ctrl,self.node(n,e,'unknown_return',r))
                for target in d['succ'][b]:
                    for r in FIELDS:self.add(self.node(n,target,'block_in',r),cur[r],self.node(n,seq[-1],'control'))
        self.phase_times['graph_build']=time.monotonic()-t;return self
    def closure(self,seeds):
        seen=set();q=list(seeds)
        while q:
            v=q.pop()
            if v not in seen:seen.add(v);q.extend(self.deps[v]-seen)
        return seen
    def refine(self,max_visits=20000):
        """Global local-memory edge refinement, preserving unknown aliases,
        predicated or partial writes and all call/opaque barriers."""
        t=time.monotonic()
        for v,(start,fact) in self.load_queries.items():
            if not ordinary_sram(fact):continue
            frontier={start};seen=set();out=set();bypass=kills=0;budget=False
            while frontier:
                x=frontier.pop()
                if x in seen:continue
                seen.add(x)
                if len(seen)>max_visits:budget=True;break
                kind,prev,details=self.memflow.get(x,('barrier',None,None))
                if kind=='phi':
                    if self.deps[x]:frontier.update(self.deps[x]-seen)
                    else:out.add(x)
                elif kind=='store':
                    sf,pred,addr,data=details
                    if ordinary_sram(sf) and not overlap(sf,fact):frontier.add(prev);bypass+=1
                    elif ordinary_sram(sf) and not pred and covers(sf,fact):out.update((addr,data));kills+=1
                    else:out.add(x)
                else:out.add(x)
            if budget or not out:continue
            if out!={start}:
                self.deps[v].discard(start);self.deps[v].update(out);self.stats['refined_loads']+=1;self.stats['disjoint_store_bypasses']+=bypass;self.stats['covering_store_stops']+=kills
        self.phase_times['memory_refinement']=time.monotonic()-t;return self
    def snapshot(self,live):
        per={};num=total=0;field_counts=collections.Counter();relevant_ins=set()
        for j in live:
            n,e,k,r=self.nodes[j]
            if k not in ('block_in','formal_in','formal_out','actual_in','external_input','architectural_input','unknown_return'):relevant_ins.add((n,e))
        for n,d in self.info.items():
            points={}
            for e,state in d['before'].items():
                fields=[r for r in FIELDS if state[r] in live];points[hex(e)]=fields;num+=sum(type(r)==int and r<13 for r in fields);total+=13;field_counts.update(fields)
            per[n]=dict(entry=hex(self.funcs[n].entry),points=points,entry_fields=[r for r in FIELDS if self.formal(n,'formal_in',r) in live],absolute_addresses={hex(e):[hex(a),s] for e,(a,s) in d['facts'].items()},sram_slots=sorted({(hex(a),s) for a,s in d['facts'].values() if ordinary_sram((a,s))}),opaque_addresses=[hex(e) for e,role in d['roles'].items() if role[0]=='opaque'])
        return dict(relevant_nodes=len(live),relevant_instruction_locations=len(relevant_ins),candidate_gpr_slots=num,total_gpr_slots=total,field_counts=dict(field_counts),functions=per)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('capture');p.add_argument('--out',required=True);p.add_argument('--graph',action='store_true');a=p.parse_args();data,fs=load_capture(a.capture);M.CONFIG.update(data['configuration']);t=time.monotonic();g=Upfront(fs).build();initial=g.closure(g.seeds);initial_stats=g.snapshot(initial);initial_edges=sum(map(len,g.deps));print('Initial',len(g.nodes),'nodes',initial_edges,'edges',len(initial),'relevant',flush=True)
    g.refine();live=g.closure(g.seeds);final=g.snapshot(live)
    result=dict(scope='experimental recovered CFG, all discovered function entries; context-insensitive candidate relevance only; not production IRQ analysis',capture_sha256=hashlib.sha256(pathlib.Path(a.capture).read_bytes()).hexdigest(),statistics=dict(g.stats),initial={k:v for k,v in initial_stats.items() if k!='functions'},refined={k:v for k,v in final.items() if k!='functions'},graph_nodes=len(g.nodes),initial_edges=initial_edges,graph_edges=sum(map(len,g.deps)),resolved_calls=len(g.calls),seed_nodes=len(g.seeds),phase_times=g.phase_times,elapsed_seconds=time.monotonic()-t,functions=final['functions'])
    pathlib.Path(a.out+'.json').write_text(json.dumps(result,separators=(',',':')),encoding='utf8')
    if a.graph:
        with gzip.open(a.out+'_graph.json.gz','wt',encoding='utf8') as out:json.dump(dict(nodes=g.nodes,dependencies=[sorted(s) for s in g.deps],seeds=sorted(g.seeds),relevant_nodes=sorted(live)),out,separators=(',',':'))
    print(json.dumps({k:v for k,v in result.items() if k!='functions'},indent=2),flush=True)
if __name__=='__main__':main()
