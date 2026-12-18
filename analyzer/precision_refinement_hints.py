"""Rank unresolved stores by observed local NVIC specificity loss.
Only a query-target heuristic; never supplies memory values or changes transfer semantics.
Successor states can include other incoming edges, so this is not causal proof.
"""
import collections
from functools import lru_cache

def rank(report):
    n=report['configuration']['irq_count'];states=report['states']
    @lru_cache(maxsize=None)
    def exact(sid):
        rows=[[a['nvic']['overrides'].get(str(k),a['nvic']['default'])[f]
               for k in range(n) for f in ('enabled','priority')] for a in states[sid]['alternatives']]
        return sum(all(x['kind']=='constant' for x in col) and len({x['value'] for x in col})==1 for col in zip(*rows))
    diagnostics={(d['instance_id'],d['address']) for d in report['diagnostics'] if d['code']=='UNRESOLVED_STORE' and d.get('instance_id') is not None and d.get('address') is not None}
    functions={f['name']:{i['address']:i for i in f['instructions']} for f in report['functions']}
    scores=collections.Counter(); counts=collections.Counter(); sites=collections.defaultdict(set)
    for inst in report['instances']:
        if not inst['final_input_reachable']:continue
        name=inst['function_name'];ins=functions[name]; obs={s['address']:s['state_id'] for s in inst['instruction_states']}
        for ea,sid in obs.items():
            if (inst['instance_id'],ea) not in diagnostics:continue
            successors=[exact(obs[s]) for s in ins[ea]['successors'] if s in obs]
            if not successors:continue
            loss=max(0,exact(sid)-min(successors))
            if loss:
                scores[name]+=loss; counts[name]+=1; sites[name].add(ea)
    return [dict(function=name,score=scores[name],observations=counts[name],sites=[hex(e) for e in sorted(sites[name])]) for name in sorted(scores,key=lambda n:(-scores[n],n))]

def choose(report,existing,known_functions,limit):
    rows=rank(report)
    choices=[r['function'] for r in rows if r['function'] not in existing and r['function'] in known_functions][:limit]
    return choices,rows
