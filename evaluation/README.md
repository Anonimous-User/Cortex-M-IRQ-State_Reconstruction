# Final evaluation

Only the frozen, untuned real-world evaluation is reported here. No targeted precision-improvement runs are included.

## Artifacts

| File | Purpose |
| --- | --- |
| [recovery_results.csv](recovery_results.csv) | Eight usable firmware targets; exact raw counts, percentages, timing and audit summaries |
| [recovery_results.json](recovery_results.json) | Same data as machine-readable JSON |
| [target_status.csv](target_status.csv) | All 23 attempted targets: 8 usable, 11 budget-exceeded, 4 excluded |
| [firmware_inventory.csv](firmware_inventory.csv) | Exact firmware names, original SHA-256 hashes, capture hashes where available, hardware configuration |
| [raw_results.zip](raw_results.zip) | Recorded logs, per-instruction state reports, diagnostics and batch status records from the final evaluation |
| [raw_results_manifest.json](raw_results_manifest.json) | Original and packaged SHA-256 hashes for archived outputs |
| [correctness_audit/](correctness_audit/) | Independent spot-audit tools and recorded results |

The raw archive is structured into evaluation batches solely to preserve original evidence. Paths containing the local computer user's name were anonymized in public copies; the report values, counts, configuration, diagnostics and timings remain unchanged. The manifest identifies original and packaged byte hashes.

Extract the raw archive into a local directory to inspect full reports:

```bash
python -m zipfile -e evaluation/raw_results.zip evaluation/reproduction
```

## Evaluation definitions

Concrete recovery = number of single-valued observations / all evaluated observations.

Finite-set recovery = number of bounded multi-value observations / all evaluated observations.

Unknown observations remain in the denominator. Unevaluated instructions are excluded. CPU masks count instruction-context pairs; each NVIC field counts instruction-context pairs multiplied by the number of modeled external IRQs. The reports use root-connected final-input observations, not all discovered instructions, and the fields are not independent runtime trials.

Runtime for each batch target is the saved batch wall-clock elapsed time. Robot uses the recorded 59.80 s evaluation time plus 5.41 s preprocessing time; its original full ELF and IDA capture are not available in the supplied results. A 3600 s evaluator budget excludes some overhead, so recorded batch wall-clock time can exceed 3600 s.

The eight usable reports are the quantitative sample. Eleven eligible targets exceeded the time budget and four runs are excluded because they did not establish usable application reachability or failed input/reset verification. A run's mere completion does not make it a valid full-application evaluation.

## Independent correctness audit

The audit compares selected reconstructed fields against separate limited reference checks: direct decoded instruction effects, mask-only propagation, concrete startup replay and known-argument NVIC calls. An exact value equals the expected value. A finite set containing the expected value is compatible, not exact. Unknowns are inconclusive. No contradictions were recorded among checked non-unknown recoveries; this gives 100% audited agreement on selected facts for each usable sample, not 100% global correctness.

Audit counts overlap and are not additive. Audits vary in depth, depend on recovered control flow and assumptions, and do not independently certify all instruction decodings, paths, or runtime interactions. Read [correctness_audit/README.md](correctness_audit/README.md) for details.

## Firmware sources

The following names identify the upstream firmware research repositories and their artifacts throughout this project.

| Name used here | Upstream repository |
| --- | --- |
| P2IM | [RiS3-Lab/p2im-real_firmware](https://github.com/RiS3-Lab/p2im-real_firmware) |
| uEmu | [MCUSec/uEmu](https://github.com/MCUSec/uEmu) |
| SAFIREFUZZ | [pr0me/safirefuzz-experiments](https://github.com/pr0me/safirefuzz-experiments) |
| DICE | [RiS3-Lab/DICE-DMA-Emulation](https://github.com/RiS3-Lab/DICE-DMA-Emulation) |
| Pretender | [ucsb-seclab/pretender](https://github.com/ucsb-seclab/pretender) |

The results table uses shorter application names for readability. The corresponding exact input filenames are:

| Results label | Original firmware filename |
| --- | --- |
| Robot | `P2IM.Robot.elf` |
| Drone | `P2IM.Drone.elf` |
| Reflow Oven | `P2IM.Reflow_Oven.elf` |
| Soldering Iron | `P2IM.Soldering_Iron.elf` |
| Heat Press | `P2IM.Heat_Press.elf` |
| STM32 Sine | `stm32_sine.elf` |
| NXP HTTP | `nxp_lwip_http.elf` |
| MIDI Synthesizer | `MIDI-Synthesizer.elf` |

See [firmware_inventory.csv](firmware_inventory.csv) for all tested filenames, SHA-256 hashes and hardware configurations. The repository links are acquisition starting points; a rebuilt firmware or recreated IDA capture may differ from the exact recorded input.

Third-party firmware binaries and generated IDA captures are not redistributed here because redistribution permissions have not been verified. Obtain authorized copies, compare the firmware hashes, and place the matching ELF/capture pairs in `evaluation/inputs/`. The original Robot ELF and capture are unavailable in the evaluation archive; its final report and recorded ELF hash remain included.

The recorded results use the final untuned approach, with target-specific hardware compatibility. Current source filenames and imports were made descriptive for distribution; the analysis algorithms and evaluation settings were not changed. The recorded raw reports retain their original code/command labels.
