import json,glob,os,collections,struct,hashlib,re
from pathlib import Path
base=Path(os.environ.get('IRQ_AUDIT_ROOT', '/tmp/irqcheck'))
ps=[p for p in base.glob('**/*_frozen.json') if not any(s in p.name for s in ['3Dprinter','door_lock','thermostat'])]+list(base.glob('**/Robot_generic.json'))

def load(p):return json.load(open(p))
def val(x):return x.get('value') if x.get('kind')=='constant' else None
def field(a,f,q=None):
 if q is None:return a[f]
 return a['nvic']['overrides'].get(str(q),a['nvic']['default'])[f]
def check(st,f,q,v):
 xs=[field(a,f,q) for a in st['alternatives']]
 if not xs:return 'unknown'
 if all(x['kind']=='constant' and x['value']==v for x in xs):return 'exact'
 if any(x['kind']=='unknown' for x in xs):return 'unknown'
 if any(x['kind']=='constant' and x['value']==v for x in xs):return 'contains'
 if any(x['kind']=='set' and v in x.get('values',[]) for x in xs):return 'contains'
 if any(x['kind'] not in ('constant','set') for x in xs):return 'unknown'
 return 'contradiction'
def elf_read(p):
 b=p.read_bytes(); assert b[:5]==b'\x7fELF\x01' and b[5]==1
 off=struct.unpack_from('<I',b,28)[0]; sz,n=struct.unpack_from('<HH',b,42); seg=[]
 for j in range(n):
  t,o,v,pa,fs,ms,fl,al=struct.unpack_from('<8I',b,off+j*sz)
  if t==1:seg.append((v,o,fs))
 def read(a,n):
  for v,o,s in seg:
   if v<=a and a+n<=v+s:return b[o+a-v:o+a-v+n]
 return read,b

def operand(o,regs):
 if o[0] in ('imm','lit'):return o[1]
 if o[0]=='reg':return regs.get(o[1])
 if o[0]=='shifted':
  x=regs.get(o[1]); s=o[3];return shift(x,o[2],s)
 return None
def shift(x,k,s):
 if x is None or s is None or not 0<=s<32:return None
 if k=='lsl':return (x<<s)&0xffffffff
 if k=='lsr':return (x&0xffffffff)>>s
 return None
def step(a,regs):
 m=a['mn']; ops=a['ops'];r=dict(regs)
 if a.get('cond') or a.get('is_call'):return {}
 if m in ('str','strb','strh','cmp','cmn','tst','nop','cpsid','cpsie','msr'):return r
 if m.startswith('it'):return {}
 if not ops or ops[0][0]!='reg':return {}
 dest=ops[0][1]; args=[operand(x,r) for x in ops[1:]];x=None
 if m in ('mov','movs','movw','ldr') and len(args)==1:x=args[0]
 elif m=='movt' and len(args)==1 and args[0] is not None and dest in r:x=(r[dest]&0xffff)|(args[0]<<16)
 elif m in ('add','adds','sub','subs','and','ands','orr','orrs','eor','eors','bic','bics','lsl','lsls','lsr','lsrs','rsb','rsbs'):
  if len(args)==1:args=[r.get(dest)]+args
  if len(args)==2 and None not in args:
   u,v=args; op=m.rstrip('s') if m not in ('lsls','lsrs') else m[:-1]
   if op in ('lsl','lsr'):x=shift(u,op,v)
   else:x={'add':lambda:u+v,'sub':lambda:u-v,'and':lambda:u&v,'orr':lambda:u|v,'eor':lambda:u^v,'bic':lambda:u&~v,'rsb':lambda:v-u}.get(op,lambda:None)()
 elif m in ('uxtb','uxth') and len(args)==1 and args[0] is not None:x=args[0]&(255 if m=='uxtb' else 65535)
 elif m not in ('ldr','ldrb','ldrh','ldrsb','ldrsh','mrs'):return {}
 if x is None:r.pop(dest,None)
 else:r[dest]=x&0xffffffff
 return r

def derive(a,am,pred):
 chain=[];cur=a['ea'];seen={cur}
 for _ in range(30):
  pp=pred[cur]
  if len(pp)!=1:break
  p=pp[0]; prev=am[p]
  if p in seen or prev['succs']!=[cur] or prev.get('cond') or prev.get('is_call'):break
  chain.append(prev);seen.add(p);cur=p
 r={}
 for prev in reversed(chain):r=step(prev,r)
 return r

def expected(a,regs,irq,bits):
 m=a['mn'];ops=a['ops'];res=[]
 if m in ('cpsid','cpsie') and ops==[['cpsflags','i']]:return [('primask',None,int(m=='cpsid'))]
 if m=='msr' and len(ops)==2:
  # sys operands inspected separately
  return res
 if m not in ('str','strb','strh') or len(ops)!=2:return res
 v=operand(ops[0],regs);mem=ops[1];addr=None
 if v is None:return res
 if mem[0]=='mem' and len(mem)==3 and mem[1] in regs:addr=(regs[mem[1]]+mem[2])&0xffffffff
 if mem[0]=='memx' and len(mem)==4 and mem[1] in regs and mem[2] in regs:addr=(regs[mem[1]]+(regs[mem[2]]<<mem[3]))&0xffffffff
 if addr is None:return res
 width={'str':4,'strb':1,'strh':2}[m]
 # Only architecturally straightforward aligned word ISER/ICER and byte/word aligned priority accesses.
 for base,enabled in [(0xe000e100,True),(0xe000e180,False)]:
  if width==4 and base<=addr<base+4*((irq+31)//32) and addr%4==0:
   for bit in range(32):
    q=(addr-base)*8+bit
    if q<irq and (v>>bit)&1:res.append(('enabled',q,enabled))
 if 0xe000e400<=addr and addr+width<=0xe000e400+irq and addr%width==0:
  for j in range(width):res.append(('priority',addr-0xe000e400+j,((v>>(8*j))&255)&(255<<(8-bits))))
 return res

results=[]
for p in sorted(ps):
 d=load(p); name=p.name.replace('_frozen.json','').replace('_generic.json',''); irq=d['configuration']['irq_count']; bits=d['configuration']['prio_bits']; st=d['states']; fs={f['address']:f for f in d['functions']}; cs=list(base.glob('**/'+name+'.elf_adapter_debug.json')); cap=load(cs[0]) if cs else None
 am={a['ea']:a for f in cap['functions'] for a in f['instructions']} if cap else {};pred=collections.defaultdict(list)
 for a in am.values():
  for s in a['succs']:pred[s].append(a['ea'])
 bc=collections.Counter(); rootv=None
 if cap:
  elf=cs[0].with_name(name+'.elf'); read,b=elf_read(elf);sha=hashlib.sha256(b).hexdigest(); reported=d['metadata']['D6_experiment']['elf']['elf_sha256'];bc['sha_match']=sha==reported
  for ea,a in am.items():
   raw=bytes.fromhex(a['bytes']);bc['matching_bytes' if read(ea,len(raw))==raw else 'different_or_unmapped']+=1
  vec=read(d['metadata']['vector_table_address'],8);rootv=struct.unpack('<II',vec) if vec else None
 r=next(i for i in d['instances'] if 'hardware-reset root' in i['root_labels']);counts=collections.Counter(); examples=[];sites=collections.defaultdict(set)
 for f,q,v in [('primask',None,0),('basepri',None,0)]+[(f,q,v) for q in range(irq) for f,v in [('enabled',False),('priority',0)]]:counts['reset_'+check(st[r['entry_state_id']],f,q,v)]+=1
 independent={ea:expected(a,derive(a,am,pred),irq,bits) for ea,a in am.items() if not a.get('cond') and a['mn'] in ('str','strb','strh','cpsid','cpsie')}
 for i in d['instances']:
  if not i['final_input_reachable']:continue
  obs={x['address']:x for x in i['instruction_states']}; f=fs[i['function_address']]; im={a['address']:a for a in f['instructions']}; ip=collections.Counter(s for a in im.values() for s in a['successors']);
  for ea,x in obs.items():
   a=im[ea]
   if a['conditional'] or len(a['successors'])!=1 or a['call']:continue
   nx=a['successors'][0]
   if nx not in obs or ip[nx]!=1 or nx==i['function_address']:continue
   ca=am.get(ea);out=st[obs[nx]['state_id']]; inp=st[x['state_id']]
   if ca is None:continue
   if ca.get('cond') or ca['mn'] not in ('str','strb','strh','cpsid','cpsie','msr'):continue
   ev=independent.get(ea,[])
   if ev:
    for fld,q,v in ev:
     k=check(out,fld,q,v);counts['local_'+k]+=1;sites['local'].add(ea)
     if k=='contradiction' and len(examples)<20:examples.append(('local',hex(ea),i['instance_id'],a['text'],fld,q,v))
   # Conditional transfer consistency with known report inputs; require same expected effect in every alternative.
   if not ev:
    sets=[]
    for alt in inp['alternatives']:
     regs={int(k[1:]):val(z) for k,z in alt.get('registers',{}).items() if re.fullmatch(r'r\d+',k) and val(z) is not None}
     ex=expected(ca,regs,irq,bits)
     if ca['mn']=='msr' and len(ca['ops'])==2:
      op1,op2=ca['ops']; t=a['text'].upper();v=operand(op2,regs)
      if v is not None and re.search(r'\bMSR(?:\.W)?\s+PRIMASK\s*,',t):ex=[('primask',None,v&1)]
      elif v is not None and re.search(r'\bMSR(?:\.W)?\s+BASEPRI\s*,',t):ex=[('basepri',None,v&(255<<(8-bits)))]
     sets.append(set(ex))
    common=set.intersection(*sets) if sets else set()
    for fld,q,v in common:
     k=check(out,fld,q,v);counts['conditional_'+k]+=1;sites['conditional'].add(ea)
     if k=='contradiction' and len(examples)<20:examples.append(('conditional',hex(ea),i['instance_id'],a['text'],fld,q,v))
 result={'name':name,'binary':dict(bc),'vector':rootv,'root_address':hex(r['function_address']),'counts':dict(counts),'sites':{k:len(v) for k,v in sites.items()},'examples':examples};print(json.dumps(result),flush=True);results.append(result)
json.dump(results,open(base/'audit_results.json','w'),indent=2)
