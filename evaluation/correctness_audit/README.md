# Independent correctness spot audit

The final evaluation included four limited reference checks. The scripts below and their recorded outputs are unchanged from the audit package. They are not production analysis modules.

| Script | Recorded outputs | Check |
| --- | --- | --- |
| `audit.py` | `audit_results.json` | Selected captured instruction bytes, reset/vector fields and local direct effects |
| `maskaudit.py` | `maskaudit_results.json` | Independent propagation of PRIMASK and BASEPRI through selected recovered control-flow/call paths |
| `startup.py` | `startup_results.json` | Limited concrete startup replay for seven captures, up to the first call; checks at unique observed instruction sites |
| `callaudit.py` | `callaudit_results.json` | Selected known-argument NVIC enable/priority calls, deduplicated by caller instance and address |

These checks rely on recovered instructions/CFG, reset and target-specific assumptions and synchronous modeled execution. The startup replay is not a complete instruction emulator. The Sine target models an application vector reset at an offset; its inherited bootloader state is not established. Robot's original ELF/capture was unavailable for the binary-level checks.

A known value equal to the reconstruction is an exact match. A bounded set containing it is compatible, not exact. Unknowns are inconclusive. Counts overlap between methods and must not be added to estimate independent trials. There were no recorded contradictions among selected non-unknown recoveries.

## Reproduce the audit locally

Use the project root as the working directory. Extract the recorded reports and place the authorized matching firmware ELFs and captures under the same local reproduction directory. The scripts search that root recursively; avoid multiple copies of the same report or capture. Use the unchanged original project archives if exact raw inputs are available.

```bash
python -m zipfile -e evaluation/raw_results.zip evaluation/reproduction
# Copy authorized ELF/capture pairs into evaluation/reproduction/inputs/
export IRQ_AUDIT_ROOT="$PWD/evaluation/reproduction"
python evaluation/correctness_audit/audit.py
python evaluation/correctness_audit/maskaudit.py
python evaluation/correctness_audit/startup.py
python evaluation/correctness_audit/callaudit.py
```

In PowerShell, set `$env:IRQ_AUDIT_ROOT = (Resolve-Path evaluation/reproduction).Path` instead of the export command. Use Python 3.10+; no third-party Python dependencies are needed. The scripts write newly generated audit results in the specified reproduction directory, not over the saved results included here. Binary checks require the original matching inputs; without them the audit will have reduced scope. No new audit was conducted while packaging this repository.
