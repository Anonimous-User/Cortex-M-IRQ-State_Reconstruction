from pathlib import Path
exec(Path(__file__).with_name('audit.py').read_text().split('\nresults=[]')[0])
results=[]
for p in sorted(ps):
 name=p.name.replace('_frozen.json','').replace('_generic.json','');cs=list(base.glob('**/'+name+'.elf_adapter_debug.json'))
 if not cs:continue
 d=load(p);cap=load(cs[0]);am={a['ea']:a for f in cap['functions'] for a in f['instructions']};pred=collections.defaultdict(list);irq=d['configuration']['irq_count'];bits=d['configuration']['prio_bits'];fs={f['address']:f for f in d['functions']};st=d['states'];cnt=collections.Counter();sites=set();details=[];seen=set()
 for a in am.values():
  for s in a['succs']:pred[s].append(a['ea'])
 cand={}
 for a in am.values():
  if not a['is_call'] or a.get('cond') or a['mn'] not in ('bl','blx') or len(a['succs'])!=1:continue
  target=str(a['callee']).lower();regs=derive(a,am,pred);q=regs.get(0)
  if q is None or not 0<=q<irq:continue
  if target in ('hal_nvic_enableirq','nvic_enableirq','nvic_enable_irq'):cand[a['ea']]=('enabled',q,True)
  elif name=='stm32_sine' and target=='nvic_set_priority' and 1 in regs:cand[a['ea']]=('priority',q,regs[1]&(255<<(8-bits)))
 for i in d['instances']:
  if not i['final_input_reachable']:continue
  obs={x['address']:x for x in i['instruction_states']}; im={a['address']:a for a in fs[i['function_address']]['instructions']}; ip=collections.Counter(s for a in im.values() for s in a['successors'])
  for call in i['calls']:
   ea=call['call_address']
   if ea not in cand or call['status']!='evaluated' or not call['matches_final_input'] or ea not in obs:continue
   a=im[ea]
   if len(a['successors'])!=1:continue
   nx=a['successors'][0]
   if nx not in obs or ip[nx]!=1:continue
   fld,q,v=cand[ea];key=(i['instance_id'],ea,fld,q,v)
   if key in seen:continue
   seen.add(key);k=check(st[obs[nx]['state_id']],fld,q,v);cnt[k]+=1;sites.add(ea);details.append([hex(ea),i['instance_id'],fld,q,v,k])
 res={'name':name,'counts':dict(cnt),'sites':len(sites),'details':details};print(name,dict(cnt),len(sites),details[:8],flush=True);results.append(res)
json.dump(results,open(base/'callaudit_results.json','w'),indent=2)
