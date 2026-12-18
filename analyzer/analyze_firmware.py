"""Standalone firmware analysis entry point. Coordinates preprocessing, context-sensitive evaluation and report generation.
Run using a byte-verified matching ELF for sparse memory mode.
"""
import argparse, pathlib, time, sys, json
import irq_analysis_core as M
import hardware_profiles as H
from dataclasses import asdict
import dependency_graph as G
from matched_dependencies import Index, verified_reset_sp
from value_and_sparse_memory import SparseMemory,select_slots
from capture_replay import load_capture,BudgetReached

def prepare(data,fs,elf,targets,live=False):
    t=time.monotonic();sp,info=verified_reset_sp(elf,data,fs)
    if not all(H.ACTIVE.valid_sp(v) for v in sp.values()):raise ValueError('initial MSP outside supported main SRAM')
    g=G.Upfront(fs).build().refine();idx=Index(g)
    slots,selection=select_slots(g,idx,sp,{data['reset_name'],*data['isr_names']},targets)
    if live:
        from register_liveness import Liveness
        from symbolic_memory_summaries import SymbolicLiveness
        from packed_state_projection import CompressedLiveness
        from irq_relevance import IRQRelevance
        M._D63_LIVENESS=IRQRelevance(fs,g,roots=(set(fs) if M.CONFIG['mode']=='relative' else {data['reset_name'],*data['isr_names'],*M.CONFIG['entry_functions']})) if live=="irq" else ({"hybrid":CompressedLiveness,"compressed":CompressedLiveness,"summaries":SymbolicLiveness}.get(live,Liveness))(fs,g)
    from stack_relative_memory import HybridMemory
    return (HybridMemory if live in ("hybrid","irq") else SparseMemory)(slots,sp),dict(elf=info,selection=selection,slots=[(hex(a),s) for a,s in sorted(slots)],preprocessing_seconds=time.monotonic()-t)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('capture',type=pathlib.Path);p.add_argument('--elf',type=pathlib.Path);p.add_argument('--stage',choices=['baseline','instructions','memory','liveness','summaries','compressed','hybrid','irq'],default='memory');p.add_argument('--demand-function',action='append',default=[]);p.add_argument('--seconds',type=float,default=1800);p.add_argument('--l1',action='store_true');p.add_argument('--p23',action='store_true');p.add_argument('--loop-iterations',type=int,default=4096);p.add_argument('--loop-steps',type=int,default=100000);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--contexts',type=int,default=None);p.add_argument('--device-profile',choices=sorted(H.PROFILES),default=H.NATIVE.name);p.add_argument('--broad-sram',action='store_true');p.add_argument('--memory-cap',type=int,default=128);p.add_argument('--nvic-overflow',action='store_true');p.add_argument('--refine-report',type=pathlib.Path);p.add_argument('--refine-top',type=int,default=1);a=p.parse_args()
    if a.refine_report and (a.stage!='irq' or a.refine_top<1):p.error('refinement requires IRQ stage and positive top count')
    if a.p23 and (a.stage!='irq' or not a.l1):p.error('P23 requires --stage irq --l1')
    if a.l1 and a.stage!='irq':p.error('L1 requires --stage irq')
    if min(a.loop_iterations,a.loop_steps)<1:p.error('positive loop budgets required')
    if a.seconds<0:p.error('seconds must be nonnegative')
    if a.stage in ('memory','liveness','summaries','compressed','hybrid','irq') and not a.elf:p.error('memory requires matching ELF')
    profile=H.configure(a.device_profile)
    d,fs=load_capture(a.capture);config=dict(d['configuration']);config['ida_comments']=False
    if profile is not H.NATIVE and (config['irq_count']!=profile.irq_count or config['prio_bits']!=profile.prio_bits or d['metadata']['vector_table_address']!=profile.vector):p.error('capture hardware does not match profile')
    if a.contexts is not None:config['max_contexts']=a.contexts
    if a.memory_cap<1 or (a.contexts is not None and a.contexts<1):p.error('positive limits required')
    M._NVIC_OVERFLOW=a.nvic_overflow;M.CONFIG.update(config);M._D6_INSTRUCTIONS=a.stage!='baseline';M.TOOL_VERSION='6G.5' if a.stage=='baseline' else '6G.5-D6.1' if a.stage=='instructions' else '6G.5-D6.4-experimental' if a.stage=='irq' else '6G.5-D6.3cd-experimental' if a.stage=='hybrid' else '6G.5-D6.3d-experimental' if a.stage=='compressed' else '6G.5-D6.3b-experimental' if a.stage=='summaries' else '6G.5-D6.3-experimental' if a.stage=='liveness' else '6G.5-D6.2-experimental'
    metadata=dict(device_profile=asdict(profile),stage=a.stage,production=False,arithmetic=M._D6_INSTRUCTIONS,absolute_sparse_memory=a.stage in ('memory','liveness','summaries','compressed','hybrid','irq'))
    if a.refine_report:
        import hashlib
        from precision_refinement_hints import choose
        prior=json.loads(a.refine_report.read_text(encoding='utf8'))
        if prior.get('metadata',{}).get('D6_experiment',{}).get('elf',{}).get('elf_sha256') != hashlib.sha256(a.elf.read_bytes()).hexdigest():p.error('refinement report must match ELF hash')
        if prior['configuration']['irq_count']!=config['irq_count']:p.error('refinement report IRQ count differs')
        chosen,ranked=choose(prior,a.demand_function,fs,a.refine_top)
        metadata['precision_guided_selection']={'source_report_sha256':hashlib.sha256(a.refine_report.read_bytes()).hexdigest(),'previous_explicit_targets':list(a.demand_function),'added_targets':chosen,'ranking':ranked,'scope':'observed local loss heuristic, not causal proof; selection hints only'}
        a.demand_function.extend(chosen)
    if a.stage in ('memory','liveness','summaries','compressed','hybrid','irq'):
        M._D6_MEMORY,extra=prepare(d,fs,a.elf,a.demand_function,a.stage if a.stage in ('liveness','summaries','compressed','hybrid','irq') else False);metadata.update(extra)
        M._D6_MEMORY.max_slots=a.memory_cap
        if a.broad_sram:M._D6_MEMORY.wanted=M._D6_MEMORY.in_sram
        metadata['retention_experiment']=dict(broad_sram=a.broad_sram,max_slots=a.memory_cap,demand_functions=a.demand_function,max_contexts=config['max_contexts'])
        metadata['limitations']='Known absolute SRAM slots only; unknown-SP roots lose relative-frame tracking; memory cap 128; 4096-byte stack retention window; no A6 projection/templates in memory mode; unresolved calls/unknown writes invalidate SRAM; direct target map and synchronous AAPCS model; no startup exemptions.'
    if a.stage in ('hybrid','irq'):metadata['limitations']=metadata['limitations'].replace('Known absolute SRAM slots only; unknown-SP roots lose relative-frame tracking', 'Absolute SRAM plus root-relative stack; valid stack-derived accesses assumed SRAM; unknown absolute/relative alias writes discard facts; relative states bypass memory summary projection')
    if a.stage=='irq':metadata['limitations']=metadata['limitations'].replace('memory cap 128',f'memory cap {a.memory_cap}')
    if a.broad_sram:metadata['limitations']+=' Broad concrete SRAM retention; selected slots prioritized at cap.'
    if a.stage=='irq':metadata['limitations']+=' IRQ-only return demand is unioned across captured call sites; flags/control/store operands retained; memory outputs pruned only by all-continuation must-overwrite; no general memory liveness claim.'
    if M._D63_LIVENESS is not None:metadata['liveness']=dict(M._D63_LIVENESS.stats)
    if a.nvic_overflow:
        metadata['nvic_overflow']={'policy':'two reserved overflow buckets within same total cap: all external NVIC fields singleton vs other; classification uses original projected input; max_contexts=1 falls back to single bucket'}
        M.TOOL_VERSION+='-NVsplit'
    if a.p23:
        from stack_provenance import StackPolicy
        M._P23_STACK=StackPolicy(fs,M._D6_MEMORY.lo,M._D6_MEMORY.hi)
        metadata['P23']={'candidate_sites':sum(map(len,M._P23_STACK.proofs.values())), 'assumptions':'valid SRAM stack, AAPCS resolved calls, recovered CFG; exact values and SRAM invalidation unchanged'}
        M.TOOL_VERSION+='-P23'
    a.out.parent.mkdir(parents=True,exist_ok=True)
    start=time.monotonic();last=start;joins=0;ev=None
    orig_eval=M.ContextEvaluator._evaluate;orig_join=M.CorrelatedState.join
    with pathlib.Path(str(a.out)+'_runtime.log').open('w',encoding='utf8',buffering=1) as log:
        def emit(s):
            line=f'[{time.monotonic()-start:9.2f}s] {s}';print(line,flush=True);print(line,file=log,flush=True)
        def counters():return dict(joins=joins,contexts=len(ev.instances) if ev else 0,restarts=ev.restarts if ev else 0,cache_hits=ev.cache_hits if ev else 0,memory_stats=dict(M._D6_MEMORY.stats) if M._D6_MEMORY else {},liveness_stats=dict(M._D63_LIVENESS.stats) if M._D63_LIVENESS else {})
        def check():
            nonlocal last
            now=time.monotonic()
            if now-last>=10:last=now;emit(repr(counters()))
            if a.seconds and now-start>=a.seconds:raise BudgetReached()
        if a.l1:
            from deterministic_loop_analysis import LoopPolicy
            M._L1_LOOPS=LoopPolicy(fs,a.loop_iterations,a.loop_steps,check)
            metadata['L1']={'iterations':a.loop_iterations,'steps':a.loop_steps,'eligible_loops':sum(map(len,M._L1_LOOPS.loops.values())),'scope':'deterministic call-free single-entry SCCs; report-only joins; fixed-point fallback'}
            M.TOOL_VERSION+='-L1'
        def evaluate(self,*args,**kw):
            nonlocal ev
            ev=self;check();return orig_eval(self,*args,**kw)
        def join(self,other):
            nonlocal joins
            joins+=1
            if joins%256==0:check()
            return orig_join(self,other)
        M.ContextEvaluator._evaluate=evaluate;M.CorrelatedState.join=join
        emit('Configuration '+repr(config));emit('EXPERIMENT '+repr(metadata));emit(f'Captured {len(fs)} functions, {sum(len(f.insns) for f in fs.values())} instructions')
        try:
            analyzer=M.Analyzer(fs,reset_name=d['reset_name'],isr_names=d['isr_names'],configuration=config,metadata={**d.get('metadata',{}),'D6_experiment':metadata});analyzer.root_notes=list(d.get('root_notes',[]))
            if a.stage in ('memory','liveness','summaries','compressed','hybrid','irq'):analyzer.root_notes.append('EXPERIMENTAL D6 sparse SRAM: '+metadata['limitations'])
            r=analyzer.analyze();r.export_json(str(a.out)+'.json');pathlib.Path(str(a.out)+'.txt').write_text(r.text_report(),encoding='utf8');emit('COMPLETED '+repr(r.get_statistics()));code=0
        except (BudgetReached,KeyboardInterrupt):emit('STOPPED; no completed results');code=2
        finally:
            emit(repr(counters()));M.ContextEvaluator._evaluate=orig_eval;M.CorrelatedState.join=orig_join
            if M._L1_LOOPS is not None:
                lp=M._L1_LOOPS
                pathlib.Path(str(a.out)+'_loops.json').write_text(json.dumps(dict(stats=dict(lp.stats),sites=[(n,hex(e),reason,c) for (n,e,reason),c in sorted(lp.sites.items())],last_success=[dict(function=n,header=hex(e),steps=t['steps'],header_visits=t['header_visits'],exit=hex(t['exit']),store_count=sum(t['stores'].values()),store_sites=[dict(address=hex(i),min=hex(min(a for j,a in t['stores'] if j==i)),max=hex(max(a for j,a in t['stores'] if j==i)),count=sum(c for (j,a),c in t['stores'].items() if j==i)) for i in sorted({j for j,a in t['stores']})]) for (n,e),t in sorted(lp.last_trace.items())]),indent=2),encoding='utf8')
            if M._P23_STACK is not None:
                pathlib.Path(str(a.out)+'_stack.json').write_text(json.dumps(dict(candidate_sites=sum(map(len,M._P23_STACK.proofs.values())), hits=[(n,hex(e),c) for (n,e),c in sorted(M._P23_STACK.hits.items())]),indent=2))
            if M._D6_MEMORY:
                m=M._D6_MEMORY;pathlib.Path(str(a.out)+'_memory.json').write_text(json.dumps(dict(metadata=metadata,counters=counters(),recovered_load_sites=[(n,hex(e)) for n,e in sorted(m.recovered_loads)],resolved_store_sites=[(n,hex(e)) for n,e in sorted(m.resolved)]),indent=2),encoding='utf8')
        return code
if __name__=='__main__':raise SystemExit(main())
