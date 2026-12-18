import json,re,collections
from pathlib import Path
import os
B=Path(os.environ.get('IRQ_AUDIT_ROOT', '/tmp/irqcheck'))
ps=[p for p in B.glob('**/*_frozen.json') if not any(s in p.name for s in ['3Dprinter','door_lock','thermostat'])]+list(B.glob('**/Robot_generic.json'))
# independent mask-only model: domain union 0,1,unknown; bit 1 zero, bit 2 one, bit 4 other (BASEPRI)
def effect(a,field):
 t=a['text'].upper(); m=a['mnemonic'].lower()
 if m in ('svc','bkpt','udf','hvc','smc','eret') or a.get('unresolved_exit'):return 3 if field=='primask' else 7
 if m=='msr' and re.search(r'\b'+('PRIMASK' if field=='primask' else 'BASEPRI(?:_MAX)?')+r'\s*,',t):return 3 if field=='primask' else 7
 if field=='primask' and re.search(r'\bCPSID\s+I\b',t):return 2
 if field=='primask' and re.search(r'\bCPSIE\s+I\b',t):return 1
 return None

def observed(st,field,v):
 xs=[a[field] for a in st['alternatives']]
 if all(x['kind']=='constant' and x['value']==v for x in xs):return 'exact'
 if any(x['kind']=='unknown' for x in xs):return 'unknown'
 if any((x['kind']=='constant' and x['value']==v) or (x['kind']=='set' and v in x.get('values',[])) for x in xs):return 'contains'
 if any(x['kind'] not in ('set','constant') for x in xs):return 'unknown'
 return 'contradiction'
results=[]
for p in sorted(ps):
 d=json.load(open(p)); name=p.name.replace('_frozen.json','').replace('_generic.json',''); fs={f['address']:f for f in d['functions']}; inst={i['instance_id']:i for i in d['instances'] if i['final_input_reachable']}; st=d['states']; calls={};
 # Use final report links as recovered CFG evidence only, not entry or exit state values.
 for id,i in inst.items():
  c=collections.defaultdict(list)
  for x in i['calls']:
   if x['matches_final_input']:c[x['call_address']].append(x)
  calls[id]=c
 summary={};results_f={};ex=[]
 for field,top in [('primask',3),('basepri',7)]:
  # Prove mask neutrality only if every captured instruction is neutral and every call is resolved to a proven-neutral callee.
  neutral=set(inst)
  while True:
   bad=set()
   for id in neutral:
    i=inst[id];f=fs[i['function_address']]
    for a in f['instructions']:
     if effect(a,field) is not None:bad.add(id);break
     if a['call']:
      edges=calls[id].get(a['address'],[])
      if not edges or any(e['status']!='evaluated' or e['callee_instance_id'] not in neutral for e in edges):bad.add(id);break
   if not bad:break
   neutral-=bad
  # Evaluate per instance, joining all CFG paths, including those absent from report. Unknown call results conservatively top.
  incoming=collections.defaultdict(int); work=collections.deque();states=collections.defaultdict(dict)
  for r in d['roots']:
   id=r['instance_id']
   if id not in inst:continue
   v=1 if 'hardware-reset root' in r['labels'] else top
   incoming[id]|=v;work.append(id)
  while work:
   id=work.popleft();i=inst[id];f=fs[i['function_address']];am={a['address']:a for a in f['instructions']};entry=i['function_address']
   if entry not in am:continue
   iv=incoming[id];seen={entry:iv};q=collections.deque([entry]);
   while q:
    ea=q.popleft();a=am[ea];v=seen[ea];effect_value=effect(a,field);out=v if effect_value is None else effect_value
    if a.get('conditional'):out|=v
    if a['call']:
     edges=calls[id].get(ea,[])
     for e in edges:
      ci=e['callee_instance_id']
      if e['status']=='evaluated' and ci in inst and (incoming[ci]|v)!=incoming[ci]:incoming[ci]|=v;work.append(ci)
     if not edges or any(e['status']!='evaluated' or e['callee_instance_id'] not in neutral for e in edges):out=top
    for nx in a['successors']:
     if nx in am and (seen.get(nx,0)|out)!=seen.get(nx,0):seen[nx]=seen.get(nx,0)|out;q.append(nx)
   states[id]=seen
  counts=collections.Counter(); sites=set()
  for id,i in inst.items():
   for ob in i['instruction_states']:
    ea=ob['address'];v=states[id].get(ea)
    if v not in (1,2) or field=='basepri' and v!=1:continue
    ev=int(v==2);k=observed(st[ob['state_id']],field,ev);counts[k]+=1;sites.add(ea)
    if k=='contradiction' and len(ex)<10:ex.append([field,id,hex(ea),i['function_name'],ev,st[ob['state_id']]['alternatives'][0][field]])
  results_f[field]={'counts':dict(counts),'sites':len(sites),'neutral_instances':len(neutral)}
 res={'name':name,'results':results_f,'examples':ex};print(json.dumps(res),flush=True);results.append(res)
json.dump(results,open(B/'maskaudit_results.json','w'),indent=2)
