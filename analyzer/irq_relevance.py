"""IRQ-focused boundary relevance.
Conservative global union of returned-register demands over all captured call
sites, solved together with callee input liveness. Never removes CFG edges,
branch inputs, store addresses/values, or flags. Only narrow non-flag-setting
scalar computation may have its operand demand removed. Memory output kills
are must-overwrites on every modeled returning continuation, never may-writes.
"""
from collections import defaultdict, deque
import irq_analysis_core as M
import dependency_graph as G
from register_liveness import ALL, ALWAYS, ABI, PURE
from packed_state_projection import CompressedLiveness

RET=frozenset(M.CALL_CLOBBERED)-ALWAYS
# Explicit subset matching modeled non-flag-setting transfers. Retain all
# inputs to loads, stores, stack, masks, flags, exceptions, unknown effects.
DEAD_SCALAR={'mov','movw','movt','mvn','add','addw','sub','subw','orr','and','eor','bic','lsl','lsr','asr','uxtb','uxth','sxtb','sxth','rbit','clz','umull','smull','umlal','smlal','mul','mla','mls','ubfx','sbfx','rsb','neg'}

def intersection(xs):
    xs=list(xs)
    return frozenset.intersection(*xs) if xs else frozenset()

class IRQRelevance(CompressedLiveness):
    def __init__(self,fs,g=None,roots=(),root_outputs=None):
        super().__init__(fs,g)
        self.roots=frozenset(roots)
        self.root_outputs={n:frozenset(v)&RET for n,v in (root_outputs or {}).items()}
        self.callers=defaultdict(list)
        for n,f in fs.items():
            for e in self.g.info[n]['roles']:
                i=f.insns[e]
                if i.is_call and i.callee in fs:self.callers[i.callee].append((n,e))
        # Unknown standalone entry points preserve ABI outputs unless declared
        # IRQ-only roots. Explicit caller-supplied root use must be declared.
        self.boundaries={n:self.root_outputs.get(n, frozenset() if n in self.roots else RET if not self.callers[n] else frozenset()) for n in fs}
        old=self.live
        entries={n:ALL for n in fs};outputs={n:RET for n in fs}
        for rounds in range(1,65):
            tables={n:self.solve_irq(f,self.g.info[n]['roles'],entries,outputs[n]) for n,f in fs.items()}
            nxt_entries={n:tables[n].get(f.entry,ALL) for n,f in fs.items()}
            nxt_outputs={n:set(self.boundaries[n]) for n in fs}
            for child,sites in self.callers.items():
                for parent,e in sites:
                    i=fs[parent].insns[e];t=tables[parent]
                    if i.unresolved_exit or any(s not in t for s in i.succs) or (not i.succs and not i.is_return):
                        nxt_outputs[child].update(RET);continue
                    for s in i.succs:nxt_outputs[child].update(t[s]&RET)
                    if i.is_return:nxt_outputs[child].update(outputs[parent])
            nxt_outputs={n:frozenset(v) for n,v in nxt_outputs.items()}
            if nxt_entries==entries and nxt_outputs==outputs:
                self.live=tables;self.outputs=outputs;break
            # Descending fixed point; fail closed if model invariants violated.
            if any(not nxt_entries[n]<=entries[n] or not nxt_outputs[n]<=outputs[n] for n in fs):break
            entries,outputs=nxt_entries,nxt_outputs
        else:rounds=64
        if not hasattr(self,'outputs'):
            self.live=old;self.outputs={n:RET for n in fs};self.stats['irq_relevance_fallback']=1
        self.stats['irq_relevance_rounds']=rounds
        self.stats['unused_return_register_slots']=sum(len(RET-v) for v in self.outputs.values())
        self.stats['additional_dead_register_slots']=sum(len(old[n][e]-v) for n,t in self.live.items() for e,v in t.items())
        self.stats['dead_register_slots']=sum(len(set(range(13))-v) for t in self.live.values() for v in t.values())
        self.exit_dead=self.memory_boundary()
        self.stats['memory_output_kill_functions']=sum(bool(v) for v in self.exit_dead.values())
        self.stats['memory_output_kill_spans']=sum(map(len,self.exit_dead.values()))

    def solve_irq(self,f,roles,entries,outputs):
        pred=defaultdict(set)
        for e in roles:
            for s in f.insns[e].succs:
                if s in roles:pred[s].add(e)
        live={e:ALWAYS for e in roles};q=deque(roles);pending=set(q)
        while q:
            e=q.popleft();pending.remove(e);i=f.insns[e];role,r,w=roles[e]
            out=set(ALWAYS)
            for s in i.succs:out.update(live.get(s,ALL))
            if i.is_return:out.update(outputs)
            if i.unresolved_exit or (not i.succs and not i.is_return):out.update(ALL)
            if i.is_call:
                if i.callee not in entries or i.callee in M.CONFIG['mask_neutral'] or i.unresolved_exit:
                    reads=ALL;writes=set()
                else:
                    reads=entries[i.callee];writes=set(M.CALL_CLOBBERED)
                    # Callee entry needs are independent of caller live-through
                    # regs; SP is always live and preserved by the model.
            elif role=='opaque':reads=ALL;writes=set()
            else:
                reads={x for x in r if type(x)==int};writes={x for x in w if type(x)==int}
                if role in ('read_only','memory_write') or i.mn in ('adc','adcs','sbc','sbcs','adr'):
                    reads|=G.regs(i.ops);writes=set()
                if (role in ('scalar','arith') and i.mn in DEAD_SCALAR and writes and
                    not (set(w)-writes) and not (writes&out) and not i.is_return):
                    reads=set()
            v=frozenset((out-(writes if not i.cond else set()))|set(reads)|set(ALWAYS))
            if v!=live[e]:
                live[e]=v
                for p in pred[e]:
                    if p not in pending:q.append(p);pending.add(p)
        return live

    def memory_boundary(self):
        # Every call site must overwrite the same exact span before *any*
        # intervening read, call, or escape. The inherited local must-kill
        # analysis supplies this proof. Unknown continuations and roots keep
        # their entire memory output. Tail calls inherit parent exit demands.
        # Start empty; growing finite proof sets are conservative at any bound.
        result={n:frozenset() for n in self.fs}
        for _ in range(64):
            nxt={}
            for n in self.fs:
                candidates=[]
                if n in self.roots or n in self.root_outputs or not self.callers[n]:
                    nxt[n]=frozenset();continue
                for parent,e in self.callers[n]:
                    i=self.fs[parent].insns[e];t=self.dead[parent]
                    if i.unresolved_exit or (not i.succs and not i.is_return):candidates.append(frozenset());continue
                    candidates.extend(t.get(s,frozenset()) for s in i.succs)
                    if i.is_return:candidates.append(result[parent])
                nxt[n]=intersection(candidates)
            if nxt==result:break
            result=nxt
        return result

    def exit_packed(self,n,p):
        # Reuse packed projection without altering any live program-point map.
        # Dedicated private pseudo-address is never an instruction address.
        e=None
        self.live[n][e]=self.outputs[n]|ALWAYS
        self.dead[n][e]=self.exit_dead[n]
        try:
            out=self.packed(n,e,p)
            self.stats['exit_projections']+=1
            return out
        finally:
            del self.live[n][e];del self.dead[n][e]

    def register_policy(self,n,e):
        live=self.live.get(n,{}).get(e,ALL)
        return {'tracked_registers':sorted(set(range(13))&live), 'not_tracked_due_to_irrelevance':sorted(set(range(13))-live)}

    def observation_status(self,n,e,p):
        # Mark unresolved only among demanded registers; TOP due to omission
        # never appears in this list. Finite concrete alternatives are known
        # sets, not unknown. Symbolic pointer values reported separately.
        tracked=self.register_policy(n,e)['tracked_registers'];unknown=set();symbolic=set()
        for s in p.expand():
            for r in tracked:
                v=s.regs.get(r,M.VALUE_TOP)
                if M._const_members(v) is None:
                    if v[0]=='sp':symbolic.add(r)
                    else:unknown.add(r)
        return {'tracked_but_not_concretely_resolved_in_some_alternative':sorted(unknown), 'root_relative_in_some_alternative':sorted(symbolic)}
