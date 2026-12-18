import json,collections,struct,re
from pathlib import Path
# Reuse only audit helper definitions (not the frozen analyzer or the first audit's execution).
exec(Path(__file__).with_name('audit.py').read_text().split('\nresults=[]')[0])
results=[]
for p in sorted(ps):
 d=load(p);name=p.name.replace('_frozen.json','').replace('_generic.json','');cs=list(base.glob('**/'+name+'.elf_adapter_debug.json'));irq=d['configuration']['irq_count'];bits=d['configuration']['prio_bits'];st=d['states'];r=next(i for i in d['instances'] if 'hardware-reset root' in i['root_labels']);obs={x['address']:x for x in r['instruction_states']};
 if not cs:continue
 c=load(cs[0]);f=next(f for f in c['functions'] if f['entry']==r['function_address']);am={a['ea']:a for a in f['instructions']};read,b=elf_read(cs[0].with_name(name+'.elf'));msp,reset=struct.unpack('<II',read(d['metadata']['vector_table_address'],8));regs={13:msp};mem={};ea=r['function_address'];cmp=None;P=0;B=0;E=[False]*irq;Q=[0]*irq;expected_at={};visits=0;stores=0;why='budget';trace=[]
 def address(o):
  k=o[0]
  if k=='mem' and o[1] in regs:return (regs[o[1]]+o[2])&0xffffffff
  if k=='memx' and o[1] in regs and o[2] in regs:return (regs[o[1]]+(regs[o[2]]<<o[3]))&0xffffffff
  if k=='memwb' and o[1] in regs:return (regs[o[1]]+(o[2] if o[3]=='pre' else 0))&0xffffffff
 def writeback(o):
  if o[0]=='memwb' and o[1] in regs:regs[o[1]]=(regs[o[1]]+o[2])&0xffffffff
 def safe_ram(a,n):return (0x20000000<=a and a+n<=0x40000000) or (name=='nxp_lwip_http' and 0x1fff0000<=a and a+n<=0x20000000)
 while visits<100000 and ea in am:
  a=am[ea];m=a['mn'];op=a['ops'];visits+=1;expected_at.setdefault(ea,set()).add((P,B,tuple(E),tuple(Q)))
  if a.get('is_call'):why='first call';break
  if a.get('cond'):why='conditional instruction';break
  if m in ('ldr','ldrb','ldrh'):
   dest=op[0][1];v=operand(op[1],regs)
   if v is None:
    ad=address(op[1]);width={'ldr':4,'ldrb':1,'ldrh':2}[m]
    if ad is not None:
     raw=read(ad,width)
     if all(ad+j in mem for j in range(width)):v=sum(mem[ad+j]<<(8*j) for j in range(width))
     elif raw is not None:v=int.from_bytes(raw,'little')
   writeback(op[1]);
   if v is None:regs.pop(dest,None)
   else:regs[dest]=v
  elif m in ('str','strb','strh'):
   ad=address(op[1]);width={'str':4,'strb':1,'strh':2}[m];v=operand(op[0],regs)
   if ad is None:why='unknown store address';break
   if safe_ram(ad,width):
    stores+=1
    for j in range(width):
     if v is None:mem.pop(ad+j,None)
     else:mem[ad+j]=(v>>(8*j))&255
   elif ad in (0xe000ed08,0xe000ed14) and width==4:pass # VTOR and CCR, not IRQ configuration
   else:why='unmodeled MMIO store '+hex(ad);break
   writeback(op[1])
  elif m=='push':
   n=len(op[0][1])*4;sp=regs.get(13)
   if sp is None or not safe_ram(sp-n,n):why='unresolved stack';break
   regs[13]=sp-n;stores+=len(op[0][1])
  elif m=='cmp':
   x,y=[operand(o,regs) for o in op];cmp=None if x is None or y is None else (x,y)
  elif m in ('cpsid','cpsie') and op==[['cpsflags','i']]:P=int(m=='cpsid')
  elif m=='msr' and op[0]==['special','MSP']:
   v=operand(op[1],regs)
   if v is None:why='unknown MSP';break
   regs[13]=v
  elif m in ('b','bcc','bcs','beq','bne','bhi','bls','bge','blt','bgt','ble'):
   if m=='b' and len(a['succs'])==1:ea=a['succs'][0];continue
   if cmp is None or len(a['succs'])!=2:why='unresolved branch';break
   x,y=cmp; sx=x if x<2**31 else x-2**32;sy=y if y<2**31 else y-2**32
   cond={'bcc':x<y,'bcs':x>=y,'beq':x==y,'bne':x!=y,'bhi':x>y,'bls':x<=y,'bge':sx>=sy,'blt':sx<sy,'bgt':sx>sy,'ble':sx<=sy}.get(m)
   if cond is None:why='unresolved branch';break
   ea=op[0][1] if cond else next(z for z in a['succs'] if z!=op[0][1]);continue
  elif m in ('mov','movs','movw','movt','add','adds','sub','subs','and','ands','orr','orrs','bic','bics','lsl','lsls','lsr','lsrs','uxtb','uxth','nop'):
   regs=step(a,regs)
   if m.endswith('s'):cmp=None
  else:why='unsupported '+m;break
  if len(a['succs'])!=1:why='unresolved successor';break
  ea=a['succs'][0]
 counts=collections.Counter();checked=0;examples=[]
 # compare unique instruction addresses visited, not repeated concrete loop iterations or report-defined expected inputs.
 for ea,poss in expected_at.items():
  if ea not in obs:counts['not_reported_sites']+=1;continue
  if len(poss)!=1:continue
  checked+=1;P,B,E,Q=next(iter(poss));out=st[obs[ea]['state_id']]
  for fld,q,v in [('primask',None,P),('basepri',None,B)]+[(f,q,v) for q in range(irq) for f,v in [('enabled',E[q]),('priority',Q[q])]]:
   k=check(out,fld,q,v);counts[('nvic_' if q is not None else 'mask_')+k]+=1
   if k=='contradiction' and len(examples)<8:examples.append([hex(ea),fld,q,v])
 res={'name':name,'visits':visits,'startup_stores':stores,'unique_sites':len(expected_at),'compared_sites':checked,'stop':why,'counts':dict(counts),'examples':examples};print(json.dumps(res),flush=True);results.append(res)
json.dump(results,open(base/'startup_results.json','w'),indent=2)
