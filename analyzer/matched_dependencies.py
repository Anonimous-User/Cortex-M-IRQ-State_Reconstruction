"""Matched evaluation of the upfront dependence graph.
No production state pruning or IRQ-state modifications. All results conditional
on recovered CFG, ordinary synchronous memory, and the declared frame model.
"""
import argparse, collections, json, pathlib, time, struct, hashlib
import dependency_primitives as P
import instruction_effects as E
import dependency_graph as G
import irq_analysis_core as M
import hardware_profiles as H
from capture_replay import load_capture


def frame_slot(a,size):
    return isinstance(a,tuple) and len(a)==2 and isinstance(a[1],int) and a[1]+size<=0


def region(a,size):
    if frame_slot(a,size):return 'frame',a[1],size
    if type(a)!=int or not 0<=a<=2**32-size:return 'unknown',None,size
    for kind,lo,hi in [('sram',*H.ACTIVE.graph_ram),('peripheral',0x40000000,0x40100000),('flash',*H.ACTIVE.flash),('scs',0xe000e000,0xe0010000)]:
        if lo<=a and a+size<=hi:return kind,a,size
    for kind,lo,base in [('sram_bitband',0x22000000,0x20000000),('peripheral_bitband',0x42000000,0x40000000)]:
        if lo<=a and a+size<=lo+0x2000000 and size==4 and a%4==0:
            if not (H.ACTIVE.bitband_sram if kind=='sram_bitband' else H.ACTIVE.bitband_peripheral):return 'unknown',a,size
            return kind,base+(a-lo)//32,1
    return 'unknown',a,size


def relation(a,sz,b,bsz,abi_frames=False):
    """Do not assume arbitrary distinct pointers or MMIO regions are disjoint.
    The optional ABI model treats allocated frame slots as separate objects,
    not arbitrary SP-relative offsets. Bit-band aliases are canonicalized for
    may-alias only, never used as whole-byte reaching definitions.
    """
    x,aa,s=region(a,sz);y,bb,t=region(b,bsz)
    if 'unknown' in (x,y):return 'maybe'
    if x=='frame' or y=='frame':
        if x==y:
            if a[0]!=b[0]:return 'disjoint' if abi_frames else 'maybe'
        else:
            other=y if x=='frame' else x
            if other in ('sram','sram_bitband'):return 'disjoint' if abi_frames else 'maybe'
            return 'disjoint' # stack in ordinary SRAM, no remapping/DMA
    else:
        if x.removesuffix('_bitband')!=y.removesuffix('_bitband'):return 'disjoint'
    if not G.overlap((aa,s),(bb,t)):return 'disjoint'
    return 'equal' if x==y and not x.endswith('_bitband') and aa==bb and s==t else 'overlap'


class Index:
    """Build local reaching-definition links for ALL fields before any query.
    Keep formal boundaries intact; don't follow context-insensitive formal-in
    fan-in or formal-out fan-out during evaluation.
    """
    def __init__(self,g):
        self.g=g;self.funcs=g.funcs;self.links={};self.incoming=collections.defaultdict(list);self.outgoing=collections.defaultdict(list)
        self.reach={};self.complete={};self.returns={}
        for n,d in g.info.items():
            f=g.funcs[n];self.reach[n]=set(d['owner']);self.returns[n]=[];complete=bool(d['owner'])
            for e in d['owner']:
                i=f.insns[e]
                if i.is_return and not i.is_call and not i.cond and not i.unresolved_exit:self.returns[n].append(e)
                if i.unresolved_exit or (i.is_return and (i.is_call or i.cond)) or (not i.succs and e not in self.returns[n]):complete=False
            self.complete[n]=complete
        for j,(n,e,k,r) in enumerate(g.nodes):
            if k=='block_in':self.links[j]=tuple(sorted(x for x in g.deps[j] if g.nodes[x][0]==n and g.nodes[x][3]==r and g.nodes[x][2] in ('formal_in','def','block_in')))
            elif k=='def':self.links[j]=(g.info[n]['before'][e][r],) if g.funcs[n].insns[e].cond or r==G.MEM else ()
        for n,e,t in g.calls:
            i=g.funcs[n].insns[e]
            if not i.is_return and not i.unresolved_exit:
                self.incoming[t].append((n,e));self.outgoing[n].append((t,e))
    def contexts(self,target,roots,max_depth=12,max_contexts=256):
        """Enumerate direct recovered call chains backwards from a target.
        A cut is reported, not silently treated as complete. No unknown indirect
        call targets, recursion expansion or feasibility claims.
        """
        if max_depth<1 or max_contexts<1:raise ValueError('positive context limits required')
        out=[];cuts=collections.Counter();q=[((target,None),)]
        while q:
            c=q.pop();n=c[0][0]
            if n in roots:
                out.append(c)
                if len(out)>=max_contexts:
                    if q:cuts['context_limit']+=len(q)
                    break
                continue
            if len(c)>=max_depth:cuts['depth_limit']+=1;continue
            parents=self.incoming[n]
            if not parents:cuts['no_recovered_root']+=1
            for caller,e in reversed(sorted(parents)):
                if caller in {x[0] for x in c}:cuts['recursive_chain']+=1;continue
                q.append(((caller,None),(n,e))+c[1:])
            if len(q)>max_contexts*max_depth:cuts['frontier_limit']+=len(q);break
        return out,dict(cuts)


class Matched(P.Graph):
    def __init__(self,index,abi_frames=False,max_work=100000,root_sp=None):
        self.index=index;self.g=index.g;self.funcs=index.funcs;self.reach=index.reach;self.complete=index.complete;self.returns=index.returns
        self.root_sp=root_sp or {};self.abi_frames=abi_frames;self.work=0;self.max_work=max_work;self.visits=set();self.edges=set();self.controls=set();self.reasons=collections.Counter();self.memo={};self.active=set();self.chain=[];self.structural_visits=set();self.alias_counts=collections.Counter()
    def query_store(self,c,ea):
        if not c or self.g.info[c[-1][0]]['roles'].get(ea,(None,))[0]!='store':raise ValueError('not a supported store in graph')
        return super().query_store(c,ea)
    def entering(self,c,key,size):
        if size is None and key==13 and c[0][0] in self.root_sp:
            return self.root_sp[c[0][0]] if len(c)==1 else self.before(c[:-1],c[-1][1],13)
        return super().entering(c,key,size)
    def relation(self,a,sz,b,bsz):
        rel=relation(a,sz,b,bsz,self.abi_frames);self.alias_counts[rel]+=1;return rel
    def mem(self,c,ea,loc,size):
        if region(loc,size)[0] not in ('sram','frame'):return self.fail('unmodeled or volatile load')
        return super().mem(c,ea,loc,size)
    def callee(self,c,i):
        if self.g.info[c[-1][0]]['roles'][i.ea][0]!='call' or i.is_return or i.unresolved_exit or i.callee in M.CONFIG['mask_neutral']:return None
        return super().callee(c,i)
    def _reg_after(self,c,i,r):
        role=self.g.info[c[-1][0]]['roles'][i.ea][0]
        if role=='opaque':return self.fail('opaque register effect')
        if role=='arith':
            v=E.evaluate(i,r,lambda reg:self.before(c,i.ea,reg))
            return v if v is not None else self.fail('unknown arithmetic value '+i.mn)
        if role in ('read_only','memory_write'):return self.fail('unmodeled multi-register result '+i.mn)
        return super()._reg_after(c,i,r)
    def exit_reg(self,c,e,r):
        i=self.funcs[c[-1][0]].insns[e];role,reads,writes=self.g.info[c[-1][0]]['roles'][e]
        return self.reg_after(c,i,r) if r in writes else self.before(c,e,r)
    def mem_after(self,c,i,loc,size):
        role=self.g.info[c[-1][0]]['roles'][i.ea][0]
        if role in ('arith','read_only'):return False,P.U
        if role in ('opaque','memory_write'):self.mark(c,i,'unknown-memory',loc);return True,self.fail('opaque memory effect' if role=='opaque' else 'unmodeled multi-store alias')
        return super().mem_after(c,i,loc,size)
    def reaching(self,c,ea,key,size):
        n=c[-1][0];f=self.funcs[n]
        if ea not in self.reach[n]:return self.fail('not in recovered CFG')
        field=key if size is None else G.MEM
        pending=[self.g.info[n]['before'][ea][field]];seen=set();vals=[]
        while pending:
            self.work+=1
            if self.work>self.max_work:return self.fail('graph traversal budget')
            j=pending.pop()
            if j in seen:continue
            seen.add(j);self.structural_visits.add((c,j));fn,p,k,r=self.g.nodes[j]
            assert fn==n and r==field
            if k=='formal_in':vals.append(self.entering(c,key,size));continue
            if k=='block_in':
                prev=self.index.links[j]
                if not prev:vals.append(self.fail('missing reaching definition'))
                pending.extend(prev);continue
            if k!='def':vals.append(self.fail('unexpected graph node'));continue
            i=f.insns[p];self.visits.add((c,p))
            if len(i.succs)>1 or i.cond:self.controls.add((c,p))
            if size is None:
                vals.append(self.reg_after(c,i,key))
                if i.cond:pending.extend(self.index.links[j])
            else:
                effect,val=self.mem_after(c,i,key,size)
                if effect:vals.append(val)
                if not effect or i.cond:pending.extend(self.index.links[j])
        return P.join(vals)


def run_query(index,ctx,ea,abi,root_sp=None):
    ev=Matched(index,abi_frames=abi,root_sp=root_sp);value=ev.query_store(ctx,ea)
    defs={b for _,b in ev.edges if b[0]=='definition'}
    return dict(context=ctx,address=hex(ea),destination=P.outvalue(value),graph_nodes_visited=len(ev.structural_visits),distinct_definition_instructions=len({(b[1][-1][0],b[2]) for b in defs}),functions_visited=sorted({c[-1][0] for c,_ in ev.structural_visits}),alias_counts=dict(ev.alias_counts),unknown_reasons=dict(ev.reasons),definitions=[dict(function=b[1][-1][0],address=hex(b[2]),kind=b[3],target=repr(b[4])) for b in sorted(defs,key=repr)])


def verified_reset_sp(elf,capture,fs):
    """Read architectural initial MSP from the matching ELF vector table.
    Check every captured instruction byte against a file-backed PT_LOAD VMA.
    Not a source of external SRAM alias exceptions.
    """
    raw=pathlib.Path(elf).read_bytes()
    if raw[:7]!=b'\x7fELF\x01\x01\x01':raise ValueError('requires little-endian ELF32')
    h=struct.unpack_from('<16sHHIIIIIHHHHHH',raw)
    if h[2]!=40 or h[9]!=32:raise ValueError('requires ARM ELF32 program headers')
    segments=[]
    for j in range(h[10]):
        typ,off,va,pa,filesz,memsz,flags,align=struct.unpack_from('<8I',raw,h[5]+j*h[9])
        if typ==1 and off+filesz<=len(raw):segments.append((off,va,filesz))
    def read(addr,size):
        matches=[raw[off+addr-va:off+addr-va+size] for off,va,length in segments if va<=addr and addr+size<=va+length]
        if len(matches)!=1:raise ValueError('unmapped or ambiguous file-backed ELF address '+hex(addr))
        return matches[0]
    count=0
    for f in capture['functions']:
        for i in f['instructions']:
            b=bytes.fromhex(i['bytes'])
            if read(i['ea'],len(b))!=b:raise ValueError('ELF/capture instruction mismatch '+hex(i['ea']))
            count+=1
    base=capture['metadata']['vector_table_address'];sp,reset=struct.unpack('<II',read(base,8))
    name=capture['reset_name']
    if not reset&1 or reset&~1!=fs[name].entry or not H.ACTIVE.graph_sp(sp):raise ValueError('unexpected reset vector or initial stack pointer')
    return {name:sp},dict(elf_sha256=hashlib.sha256(raw).hexdigest(),verified_instruction_bytes=count,vector_base=hex(base),initial_msp=hex(sp))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('capture');p.add_argument('--function',required=True);p.add_argument('--store',type=lambda x:int(x,0),required=True);p.add_argument('--out',required=True);p.add_argument('--max-contexts',type=int,default=256);p.add_argument('--elf',help='matching ELF to initialize reset MSP');a=p.parse_args()
    d,fs=load_capture(a.capture);M.CONFIG.update(d['configuration']);t=time.monotonic();g=G.Upfront(fs).build();idx=Index(g);prep=time.monotonic()-t
    sp,elf_info=verified_reset_sp(a.elf,d,fs) if a.elf else ({},None)
    roots={d['reset_name'],*d['isr_names']};ctx,cuts=idx.contexts(a.function,roots,max_contexts=a.max_contexts);start=time.monotonic();results=[]
    for c in ctx:
        results.append(dict(strict=run_query(idx,c,a.store,False),abi_frames=run_query(idx,c,a.store,True)))
        if sp and c[0][0] in sp:results[-1]['absolute_stack']=run_query(idx,c,a.store,False,sp)
    out=dict(scope='experimental matched direct-call chains on recovered CFG, singleton queries; no IRQ-state pruning',function=a.function,address=hex(a.store),roots=sorted(roots),graph_nodes=len(g.nodes),graph_edges=sum(map(len,g.deps)),local_links=len(idx.links),preprocessing_seconds=prep,enumerated_contexts=len(ctx),enumeration_cuts=cuts,query_seconds=time.monotonic()-start,elf_stack_initialization=elf_info,results=results)
    pathlib.Path(a.out).write_text(json.dumps(out,indent=2));print(json.dumps({**out,'results':[{mode:{k:v for k,v in x.items() if k!='definitions'} for mode,x in r.items()} for r in results]},indent=2))
if __name__=='__main__':main()
