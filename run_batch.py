"""Sequential, untuned evaluation of the frozen analyzer. Python 3.10+; no IDA needed."""
import argparse, hashlib, json, pathlib, subprocess, sys, time
ROOT=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'analyzer'))
from hardware_profiles import PROFILES,TARGETS
NATIVE=['Robot','Drone','Reflow_Oven','Soldering_Iron','Gateway']
ADDITIONAL=['Soldering-Station.elf','XML_Parser.elf','uEmu.GPSTracker.elf']
SELECTED=['stm32_sine.elf','nxp_lwip_http.elf','stm32_udp_echo_server.elf','stm32_tcp_echo_server.elf','st-plc.elf','XML_Parser.elf','uEmu.GPSTracker.elf']
SELECTED_GROUPS=dict(zip(SELECTED,[0,0,3,3,3,3,0]))
FINAL=['MIDI-Synthesizer.elf', 'GPS-Receiver.elf', 'Stepper-Motor.elf', 'Pretender.max32_rf_door_lock.elf', 'Pretender.max32_thermostat.elf']
FINAL_GROUPS=dict(zip(FINAL,[0,3,3,0,0]))
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--inputs',type=pathlib.Path,default=ROOT);p.add_argument('--only',nargs='+',default=NATIVE);p.add_argument('--seconds',type=int,default=3600);p.add_argument('--out',type=pathlib.Path,default=ROOT/'batch_results');p.add_argument('--dry-run',action='store_true');p.add_argument('--portability',action='store_true',help='run all six portability targets instead of original five unless --only specified');p.add_argument('--additional',action='store_true',help='run three additional ELF targets');p.add_argument('--selected',action='store_true',help='run seven selected firmware targets');p.add_argument('--final-batch',action='store_true',help='run five DICE/Pretender targets');a=p.parse_args();
    if sum((a.additional,a.portability,a.selected,a.final_batch))>1:p.error('choose only one batch option')
    if a.final_batch and a.only==NATIVE:a.only=FINAL
    if a.selected and a.only==NATIVE:a.only=SELECTED
    if a.additional and a.only==NATIVE:a.only=ADDITIONAL
    if a.portability and a.only==NATIVE:a.only=['CNC','PLC','Heat_Press','Steering_Control','Console','uEmu.3Dprinter.elf']
    a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=True)
    if a.seconds<1:p.error('positive time budget required')
    manifest=json.loads((ROOT/'analyzer_sha256.json').read_text());assert all(sha(ROOT/'analyzer'/n)==h for n,h in manifest.items()),'Frozen code hash mismatch'
    for name in a.only:
        elf=(a.inputs/(name if name.endswith('.elf') else 'P2IM.'+name+'.elf')).resolve();cap=pathlib.Path(str(elf)+'_adapter_debug.json');out=a.out/(elf.stem+'_frozen');rec={'elf':str(elf),'capture':str(cap),'status':'missing inputs'}
        target=elf.stem.removeprefix('P2IM.');profile=PROFILES.get(TARGETS.get(target));rec['device_profile']=profile.name if profile else None
        if elf.exists() and cap.exists():
            d=json.loads(cap.read_text(encoding='utf8'));c=d['configuration'];rec.update(elf_sha256=sha(elf),capture_sha256=sha(cap),capture_configuration=c)
            if any(c.get(k)!=v for k,v in {'mode':'absolute','max_set':32,'max_alternatives':32,'max_restarts':512}.items()):
                rec['status']='configuration mismatch';print(rec['status'],elf.name,c,flush=True)
            elif target in NATIVE and any(c.get(k)!=v for k,v in {'irq_count':43,'prio_bits':4,'prigroup':3}.items()):rec['status']='native hardware configuration mismatch'
            elif elf.name in SELECTED_GROUPS and c.get('prigroup')!=SELECTED_GROUPS[elf.name]:rec['status']='selected priority grouping mismatch'
            elif elf.name in FINAL_GROUPS and c.get('prigroup')!=FINAL_GROUPS[elf.name]:rec['status']='final batch priority grouping mismatch'
            elif profile is None or c.get('irq_count')!=profile.irq_count or c.get('prio_bits')!=profile.prio_bits or d.get('metadata',{}).get('vector_table_address')!=profile.vector:rec['status']='unsupported or mismatched device profile'
            else:
                rec['root_notes']=d.get('root_notes',[])
                cmd=[sys.executable,str(ROOT/'analyzer/analyze_firmware.py'),str(cap),'--elf',str(elf),'--device-profile',profile.name,'--stage','irq','--l1','--p23','--contexts','64','--seconds',str(a.seconds),'--out',str(out)]
                rec['command']=cmd;rec['status']='dry run' if a.dry_run else 'running';print(' '.join(cmd),flush=True)
                if a.dry_run:
                    try:
                        from capture_replay import load_capture
                        from matched_dependencies import verified_reset_sp
                        from hardware_profiles import configure
                        configure(profile.name);data,fs=load_capture(cap);sp,info=verified_reset_sp(elf,data,fs)
                        if not all(profile.valid_sp(v) for v in sp.values()):raise ValueError('initial MSP outside supported main SRAM')
                        rec.update(status='verified dry run',elf_verification=info)
                    except (ValueError,KeyError,OSError) as exc:rec.update(status='preflight failed',error=str(exc))
                else:
                    if pathlib.Path(str(out)+'.json').exists():
                        print(f'Skipping completed {out}; use a new --out directory to rerun',flush=True);continue
                    start=time.monotonic()
                    with pathlib.Path(str(out)+'_console.log').open('w',encoding='utf8') as log:
                        try:rc=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT,timeout=a.seconds+120).returncode
                        except subprocess.TimeoutExpired:rc=124
                    rec.update(exit_code=rc,total_seconds=time.monotonic()-start,status={0:'completed',2:'analysis budget exceeded',124:'wall clock timeout'}.get(rc,'failed / inspect console'))
        pathlib.Path(str(out)+'_batch.json').write_text(json.dumps(rec,indent=2),encoding='utf8');print(elf.name,rec['status'],flush=True)
if __name__=='__main__':main()
