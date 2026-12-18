# Usage and reproducibility

## Standard frozen batch invocation

From the repository root:

```bash
python run_batch.py --help
python run_batch.py --inputs evaluation/inputs --only P2IM.Drone.elf --dry-run --out evaluation/preflight
python run_batch.py --inputs evaluation/inputs --only P2IM.Drone.elf --seconds 3600 --out evaluation/runs
```

Batch options `--portability`, `--selected` and `--final-batch` select the original target lists. Use `--only` followed by exact filenames for a subset. Refer to [the input inventory](../evaluation/firmware_inventory.csv). Keep the capture adjacent to its ELF and always verify the actual hardware configuration.

The runner checks the analyzer manifest before execution. A successful dry run only checks input consistency/initial stack assumptions; possible statuses include completed, preflight failure, missing inputs, configuration mismatch and analysis budget exceeded. A completed runner status alone does not establish usable analysis of application code.

## Analyze another firmware with a supported device profile

Run the adapter from IDA to capture the target, choose the matching profile in [hardware_profiles.md](hardware_profiles.md), then invoke the existing evaluator directly:

```bash
python analyzer/analyze_firmware.py evaluation/inputs/firmware.elf_adapter_debug.json --elf evaluation/inputs/firmware.elf --device-profile STM32F103RB --stage irq --l1 --p23 --contexts 64 --seconds 3600 --out evaluation/runs/firmware
```

Replace the paths and profile. The capture's IRQ count, priority bits, vector location, mode, finite-value bounds and PRIGROUP must be appropriate. The adapter has explicit vector bases for selected evaluation filenames; on another filename it uses automatic vector discovery. Inspect the captured metadata and confirm that the expected reset root and initial MSP were found. A different hardware layout requires an appropriate profile; do not use an unrelated profile simply to bypass validation. The batch wrapper applies additional target-specific configuration validation that the direct CLI does not perform.

Use the exact options above, with no broad SRAM cap expansion, refinement hints, overflow partitioning or alternate modes, to retain the final untuned configuration. Internally exposed experimental switches are not part of the documented final workflow.

## Output interpretation

- `configuration`: abstract-state settings and interrupt model assumptions.
- `metadata`: hardware/ELF validation, preprocessing settings and analysis diagnostics.
- `functions` and `instances`: recovered functions and context-specific evaluations.
- `states`: shared abstract state records, including IRQ alternatives.
- `statistics.specificity`: per-field counts of constants, bounded sets and unknowns, under the report's scope.

Observations are pre-instruction. Multiple contexts can correspond to one static instruction address. When consuming the JSON, preserve this distinction rather than collapsing results into a single address-only result. Unknown fields are not evidence that an IRQ is disabled. Inspect coverage flags and diagnostic notes before relying on a result.
