"""Run the production IRQ evaluator on normalized IDA adapter exports, outside IDA.
No watchdog thread, no IDB changes, no change to the analysis limits.
A time budget is a cooperative stop, never a completed analysis result.
"""
import argparse, json, pathlib, time, sys
import irq_analysis_core as M


def load_capture(path):
    data=json.loads(pathlib.Path(path).read_text(encoding='utf-8'))
    names={f['entry']:f['name'] for f in data['functions']}
    if len(names)!=len(data['functions']) or len(set(names.values()))!=len(names):
        raise ValueError('duplicate captured function entry or name')
    funcs={}
    for f in data['functions']:
        fn=M.Func(f['name'],f['entry']); fn.isr=f['isr']
        inside={i['ea'] for i in f['instructions']}
        for i in f['instructions']:
            ins=M.Insn(i['ea'],i['mn'],[tuple(o) for o in i['ops']],len(bytes.fromhex(i['bytes'])),i['ida_text'].split(';')[0].rstrip())
            ins.cond=i['cond']; nxt=ins.ea+ins.size; refs=i['code_refs']; targets=[r for r in refs if r!=nxt]
            if not M.classify_flow(ins,nxt,inside,targets,names):
                ins.succs=[r for r in refs if r in inside]
                if not refs: M.mark_unresolved_exit(ins,"indirect jump or unrecognised terminator '%s': flow stops here" % ins.mn)
                elif any(r not in inside for r in refs): M.mark_unresolved_exit(ins,'unresolved external control flow: flow stops here on external edge')
            for k in ('succs','is_call','callee','is_return','cond','flow_note'):
                if getattr(ins,k)!=i[k]: raise ValueError('capture/reconstruction mismatch: %s 0x%x %s: %r != %r' %(fn.name,ins.ea,k,getattr(ins,k),i[k]))
            fn.add(ins)
        funcs[fn.name]=fn
    return data,funcs

class BudgetReached(Exception):pass

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('capture',type=pathlib.Path)
    p.add_argument('--seconds',type=float,default=300,help='cooperative runtime budget; 0 disables it')
    p.add_argument('--out',type=pathlib.Path,default=None,help='report path prefix')
    args=p.parse_args()
    if args.seconds<0:p.error('--seconds must be nonnegative')
    data,fs=load_capture(args.capture)
    config=dict(data['configuration']); config['ida_comments']=False
    prefix=args.out or args.capture.with_name(args.capture.stem+'_offline')
    prefix.parent.mkdir(parents=True,exist_ok=True)
    log=pathlib.Path(str(prefix)+'_runtime.log')
    with log.open('w',encoding='utf-8',buffering=1) as stream:
        start=time.monotonic(); last=start; joins=0; ev=None
        def emit(text):
            line='[%9.2fs] %s'%(time.monotonic()-start,text); print(line,flush=True); print(line,file=stream,flush=True)
        emit('Phase '+M.TOOL_VERSION+'; Python '+sys.version.split()[0]);emit('Configuration '+repr(config))
        emit('Captured %d functions, %d instructions; reset=%r; ISR roots=%r'%(len(fs),sum(len(f.insns) for f in fs.values()),data['reset_name'],data['isr_names']))
        orig_eval=M.ContextEvaluator._evaluate; orig_join=M.CorrelatedState.join
        def check():
            nonlocal last
            now=time.monotonic()
            if now-last>=10:
                last=now
                emit('joins=%d contexts=%s restarts=%s cache_hits=%s computed=%s invalidated=%s retained=%s'%(joins,len(ev.instances) if ev else '?',ev.restarts if ev else '?',ev.cache_hits if ev else '?',getattr(ev,'computed_results','?'),getattr(ev,'invalidated_results','?'),getattr(ev,'retained_results','?')))
            if args.seconds and now-start>=args.seconds:raise BudgetReached()
        def evaluate(self,*a,**k):
            nonlocal ev
            ev=self;check();return orig_eval(self,*a,**k)
        def join(self,other):
            nonlocal joins
            joins+=1
            if joins%256==0:check()
            return orig_join(self,other)
        M.ContextEvaluator._evaluate=evaluate; M.CorrelatedState.join=join
        try:
            analyzer=M.Analyzer(fs,reset_name=data['reset_name'],isr_names=data['isr_names'],configuration=config,metadata={**data.get('metadata',{}),'offline_adapter_capture':str(args.capture)})
            analyzer.root_notes=list(data.get('root_notes',[]))
            result=analyzer.analyze()
            result.export_json(str(prefix)+'.json')
            pathlib.Path(str(prefix)+'.txt').write_text(result.text_report(),encoding='utf-8')
            emit('COMPLETED; '+repr(result.get_statistics())); emit('joins=%d contexts=%d restarts=%d cache_hits=%d computed=%d invalidated=%d retained=%d'%(joins,len(ev.instances),ev.restarts,ev.cache_hits,ev.computed_results,ev.invalidated_results,ev.retained_results)); return 0
        except (BudgetReached,KeyboardInterrupt) as e:
            emit('STOPPED (%s); no completed result generated; joins=%d contexts=%s restarts=%s cache_hits=%s computed=%s invalidated=%s retained=%s'%(type(e).__name__,joins,len(ev.instances) if ev else '?',ev.restarts if ev else '?',ev.cache_hits if ev else '?',getattr(ev,'computed_results','?'),getattr(ev,'invalidated_results','?'),getattr(ev,'retained_results','?')));return 2
        finally:
            M.ContextEvaluator._evaluate=orig_eval;M.CorrelatedState.join=orig_join
if __name__=='__main__':raise SystemExit(main())
