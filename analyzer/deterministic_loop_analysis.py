"""Bounded deterministic evaluation of single-entry, call-free CFG loops.
No guessed exits, no address exemptions. Observation joins never feed the trace.
"""
from collections import Counter
import copy
import irq_analysis_core as M

class LoopPolicy:
    def __init__(self, fs, iterations=4096, steps=100000, check=lambda:None):
        self.iterations=iterations; self.steps=steps; self.check=check
        self.loops={n:self.discover(f) for n,f in fs.items()}; self.stats=Counter(); self.sites=Counter(); self.last_trace={}
    @staticmethod
    def discover(f):
        # Iterative Kosaraju; keep cyclic SCCs with one external entry.
        edges={e:[t for t in i.succs if t in f.insns] for e,i in f.insns.items()}
        rev={e:[] for e in edges}
        for e,ts in edges.items():
            for t in ts:rev[t].append(e)
        seen=set(); order=[]
        for e in edges:
            if e in seen:continue
            stack=[(e,False)]
            while stack:
                x,done=stack.pop()
                if done:order.append(x);continue
                if x in seen:continue
                seen.add(x);stack.append((x,True));stack.extend((t,False) for t in edges[x] if t not in seen)
        seen=set(); out={}
        for e in reversed(order):
            if e in seen:continue
            comp=set(); todo=[e]
            while todo:
                x=todo.pop()
                if x in seen:continue
                seen.add(x);comp.add(x);todo.extend(rev[x])
            if len(comp)==1 and e not in edges[e]:continue
            entries={x for x in comp if x==f.entry or any(p not in comp for p in rev[x])}
            if len(entries)!=1:continue
            # Restrict L1 to ordinary local transfers; calls, exceptions, indirect
            # control, exclusive operations and returns use original fixed point.
            ins=[f.insns[x] for x in comp]
            if any(i.is_call or i.is_return or i.unresolved_exit or i.mn in ('svc','udf','bkpt','tbb','tbh','bx','wfi','wfe') or i.mn.startswith(('strex','ldrex')) or not edges[i.ea] for i in ins):continue
            if not any(i.mn.startswith(('str','stm','push','vstr','vstm')) or i.mn in ('msr','cpsid','cpsie') for i in ins):continue
            out[next(iter(entries))]=frozenset(comp)
        return out
    def attempt(self,f,header,p,ctx):
        body=self.loops[f.name][header]; self.stats['attempts']+=1
        def fail(reason):
            self.stats['fallback_'+reason]+=1;self.sites[(f.name,header,reason)]+=1;return None
        if p.widened or len(p)!=1:return fail('merged_entry')
        # No call side effects; clone diagnostic state, publish only on success.
        local=copy.copy(ctx)
        for k,v in vars(ctx).items():
            if isinstance(v,(dict,list,set)):setattr(local,k,copy.copy(v))
        e=header;cur=p;obs={};preds={};steps=0;visits=0;stores=Counter()
        while e in body:
            if e==header:
                visits+=1
                if visits>self.iterations+1:return fail('iteration_budget')
            if steps>=self.steps:return fail('step_budget')
            steps+=1
            if steps%256==0:self.check()
            i=f.insns[e]; st=cur.single
            if st is None or cur.widened:return fail('multiple_states')
            # Require a determined predicate, even when both paths happen to
            # collapse to one state. No guessing of exit conditions.
            truth=M._truth(i,st)
            if truth is None:return fail('unknown_condition')
            obs[e]=cur if e not in obs else obs[e].join(cur)
            if truth and i.mn in ('str','strb','strh') and len(i.ops)==2:
                op=i.ops[1]
                if op[0]=='memwb' and op[3] in ('pre','post'):op=('mem',op[1],op[2] if op[3]=='pre' else 0)
                kind,addresses=M.store_target(st.regs,op)
                if kind=='addrs' and len(addresses)==1:
                    stores[(e,addresses[0])]+=1
            if M._is_branch(i):routes=M._branch_routes(i,cur,local)
            else:
                o,ex=cur.outcomes(i,local)
                if ex is not None:return fail('return')
                routes={t:o for t in i.succs if o is not None}
            if len(routes)!=1:return fail('ambiguous_route')
            t,cur=next(iter(routes.items()))
            if t not in f.insns:return fail('external_exit')
            if M._D63_LIVENESS is not None and M._D6_MEMORY is not None:
                cur=M._D63_LIVENESS.packed(f.name,t,cur)
            preds.setdefault(t,set()).add(e);e=t
        if cur.widened or len(cur)!=1:return fail('multiple_exit_states')
        for k,v in vars(local).items():
            if isinstance(v,(dict,list,set)):setattr(ctx,k,v)
        self.stats['successes']+=1; self.stats['steps_committed']+=steps; self.stats['header_visits_committed']+=visits
        self.sites[(f.name,header,'success')]+=1
        # Store trace evidence is bounded by step budget, but only retain latest
        # successful attempt per site for audit, not all contexts.
        self.last_trace[(f.name,header)] = dict(steps=steps,header_visits=visits,stores=stores,exit=e)
        return e,cur,obs,preds
