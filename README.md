# Static Reconstruction of IRQ States in ARM Cortex-M Firmware Binaries

A context-sensitive static-analysis tool for reconstructing interrupt configuration from ARM Cortex-M firmware binaries without executing them.

## What this project is for

Interrupt handlers can run asynchronously and change how firmware executes. Security tools analyzing firmware may need to know which interrupts are enabled and which are masked at a particular program location, especially when investigating interrupt-driven races, critical sections, or possible interference between main application code and interrupt handlers.

This project reconstructs interrupt configuration at instruction level and makes the information available to other firmware-analysis tools, including race analysis, fuzzing, emulation and reverse engineering. It is a supporting analysis component, not an end-to-end vulnerability detector or a full interrupt scheduler.

## What it does

The tool recovers four fields:

| Field | Meaning |
| --- | --- |
| PRIMASK | Global mask for configurable-priority exceptions |
| BASEPRI | Priority-based interrupt mask |
| NVIC enable | Enable/disable state of each modeled external interrupt |
| NVIC priority | Raw priority value of each modeled external interrupt |

Each evaluated instruction and calling context has a concrete value, bounded set of possible values, or unknown for the relevant fields. The observations describe the state **before** the instruction executes.

```mermaid
flowchart LR
    A["Firmware ELF + hardware profile"] --> B["IDA capture"]
    B --> C["Dependency, memory and liveness preprocessing"]
    C --> D["Context-sensitive abstract evaluation"]
    D --> E["Instruction-level IRQ states and diagnostics"]
```

- **Preprocessing:** recover address relationships and identify relevant register and memory state.
- **Abstract evaluation:** propagate possible values through instructions and branches, and model writes to interrupt-control registers, including computed NVIC addresses.
- **Context sensitivity:** evaluate and cache function behavior using relevant incoming state; reuse equivalent contexts and reevaluate when generalized inputs change.
- **Precision and scalability:** track selected SRAM, recognize stack-derived addresses, selectively traverse deterministic loops and bound abstract states/context growth.

See [architecture and modeling assumptions](docs/architecture.md) for details of the implementation and frozen configuration.

## Scope, assumptions and limitations

### Within scope

- Cortex-M3/M4-class firmware binaries with a supported device profile and recoverable Thumb instruction/control-flow information.
- Reconstruction of PRIMASK, BASEPRI, individual NVIC enables and raw NVIC priorities before each evaluated instruction, distinguished by function calling context.
- Static propagation of register arithmetic, selected memory values and function effects relevant to recovering interrupt configuration.

### Model assumptions

Recovered facts depend on the following assumptions:

- **Correct inputs and hardware map:** the ELF and IDA capture describe the same firmware; the recovered vector table, reset handler and control-flow graph are correct. The device profile supplies valid flash/SRAM boundaries, external IRQ count and implemented priority width. PRIGROUP is configured and assumed fixed.
- **Hardware reset:** at the verified reset root, PRIMASK and BASEPRI start at zero, external IRQs are disabled, raw NVIC priorities are zero, and the initial main stack pointer (MSP) comes from the vector table. Ordinary SRAM contents are initially unknown. Independently analyzed ISR roots start with unknown incoming interrupt configuration.
- **Execution and calling conventions:** execution follows the modeled privileged ARM Thumb instructions and synchronous AAPCS calling convention. Valid stack-derived accesses are assumed to address SRAM; executed exclusive stores (STREX) are assumed successful.
- **Unresolved effects:** the frozen configuration may assume unresolved calls and synchronous exception effects leave the tracked IRQ configuration unchanged. Unresolved indirect jump paths are excluded. The configured interrupt-neutral function whitelist also assumes those functions preserve interrupt state. These policies can miss real IRQ effects.
- **Evaluation-specific assumptions:** some recorded hardware configurations or PRIGROUP values are provisional. The STM32 Sine profile assumes architectural reset at the application entry, rather than a potentially different state inherited from a bootloader.

### Practical limitations

- Runtime input, peripheral reads, unresolved pointers and unknown branch conditions can make values impossible to determine statically. Unknown branches may retain both outcomes without proving that either path is feasible.
- Only selected ordinary SRAM cells and stack-relative locations are retained (sparse memory tracking). This does not mean other stores are ignored: modeled stores are still checked for potential IRQ-register effects. An unresolved destination that cannot be proven disjoint from NVIC can invalidate recovered NVIC information.
- Bounded abstract values and function contexts may lose precision when possible states are merged. In the frozen evaluation, the limits include 64 contexts per function, 32 values or correlated alternatives, 128 selected SRAM slots, 4096 deterministic loop iterations, 100000 deterministic loop steps and 512 context restarts. A 3600-second evaluator budget limits analysis time per target.
- Deterministic loops can be traversed when branch outcomes are known, but the tool does not generally derive symbolic loop bounds or solve arbitrary path feasibility. Other loops use fixed-point propagation.
- Incomplete disassembly, missing control-flow edges, unmodeled instructions and the unresolved-effect policies can produce missing or incorrect recoveries. Whole-program soundness and completeness have **not** been established.

### Deliberately outside scope

- Full processor or peripheral emulation, peripheral interrupt assertions, pending/active interrupt state and prediction of when an interrupt actually fires.
- Asynchronous ISR interleavings and full priority-sensitive preemption or scheduling analysis, including nested interrupt behavior.
- General-purpose analysis of unsupported architectures/devices and end-to-end race or vulnerability detection.

The output describes CPU-side interrupt configuration under the model, not a guarantee that an interrupt will execute. See [hardware profiles](docs/hardware_profiles.md) for device-specific caveats and [architecture](docs/architecture.md) for further details.

## How to use it

### Requirements

- Python 3.10 or newer (standard library only; no pip dependencies).
- IDA Pro with IDAPython to create normalized captures. IDA is **not** required to replay an existing capture or read the archived results.
- An authorized ARM Cortex-M ELF, the matching normalized IDA capture, and a correctly configured supported hardware profile.

### 1. Prepare the repository and firmware

Clone or extract the repository, then open a terminal in its root (the directory containing `run_batch.py`). Confirm Python is available:

```bash
python --version
python run_batch.py --help
```

The following example uses the evaluated P2IM Drone firmware. Obtain the matching `P2IM.Drone.elf` from the [upstream firmware sources](evaluation/README.md#firmware-sources), then place it in `evaluation/inputs/`. The firmware itself is not bundled. Check that its SHA-256 matches the Drone entry in [firmware_inventory.csv](evaluation/firmware_inventory.csv):

```bash
python -c "import hashlib; print(hashlib.sha256(open('evaluation/inputs/P2IM.Drone.elf','rb').read()).hexdigest())"
```

A rebuilt or different version of the firmware may produce different results. For a different sample, consult the inventory and substitute its exact filename, hash and hardware configuration.

### 2. Capture the firmware in IDA

1. Open the ELF in IDA without rebasing, and allow automatic analysis to finish.
2. Run `ida_capture/capture_in_ida.py` through **File > Script file**.
3. Enter the target's external IRQ count, implemented priority bits and PRIGROUP when prompted. For the recorded Drone example these are **43, 4 and 3**, respectively (profile `STM32F103RB`, vector base `0x08000000`). These are not universal defaults.
4. The script prints the exported JSON path in IDA's output window. Inspect the capture metadata to verify the vector-table address, reset root and initial stack-pointer assumptions. A matching hardware profile is required; see [hardware profiles](docs/hardware_profiles.md).
5. Place the exported JSON in `evaluation/inputs/` and name it exactly `P2IM.Drone.elf_adapter_debug.json`. In general, the batch runner expects the complete ELF filename followed by `_adapter_debug.json`.

The capture contains decoded instructions, bytes, operands, control flow, function calls and root information. It is not yet the IRQ-state analysis. Recreated captures can differ from the recorded capture due to IDA version or analysis differences.

### 3. Run the final analysis

First perform the preflight check:

```bash
python run_batch.py --inputs evaluation/inputs --only P2IM.Drone.elf --dry-run --out evaluation/preflight
```

Look for `verified dry run`. This checks the capture configuration, selected captured bytes and modeled initial stack pointer against the matching ELF; it does not verify application reachability or IRQ-state correctness.

Then run the final untuned configuration:

```bash
python run_batch.py --inputs evaluation/inputs --only P2IM.Drone.elf --seconds 3600 --out evaluation/runs
```

The batch runner invokes the frozen analyzer and records status, elapsed time and diagnostics. The original Drone run took about 53.8 minutes. The 3600-second evaluator budget excludes some overhead; actual elapsed time can be longer. Use a new output directory to repeat a previously completed run.

For a new firmware on a supported device, use the direct entry point instead of the known-target batch wrapper. For example, after preparing `firmware.elf` and its matching capture for an STM32F103RB:

```bash
python analyzer/analyze_firmware.py evaluation/inputs/firmware.elf_adapter_debug.json --elf evaluation/inputs/firmware.elf --device-profile STM32F103RB --stage irq --l1 --p23 --contexts 64 --seconds 3600 --out evaluation/runs/firmware
```

Replace the paths and device profile as appropriate. The direct entry point does not perform all of the batch runner's target-specific validation; verify the actual device, vector location, IRQ count, priority bits and PRIGROUP. The options shown select the final untuned configuration. See [usage and reproducibility](docs/usage.md) for more detail.

### 4. Read the results

For a completed Drone batch run, the output prefix is `evaluation/runs/P2IM.Drone_frozen`.

| Output suffix | Purpose |
| --- | --- |
| `.json` | Machine-readable functions, calling contexts, abstract states, specificity statistics and diagnostics |
| `.txt` | Human-readable instruction-level report |
| `_batch.json` | Batch status, input hashes, configuration and elapsed time |
| `_console.log`, `_runtime.log` | Progress and diagnostic messages |
| `_loops.json`, `_memory.json`, `_stack.json` | Supporting analysis diagnostics |

An actual excerpt from the recorded Drone report:

```text
Function Reset_Handler @ 0x08004F44 (1 instances)
  instance 1: Reset_Handler
    0x08004F44  PRIMASK 0, BASEPRI 0x00 | NVIC default=OFF@0x00 | possibly mask-permitted {} ; MOVS    R1, #0
```

At the first instruction of the reset handler, the modeled PRIMASK and BASEPRI are both zero, with all modeled external interrupts disabled at raw priority zero. The report describes the state **before** the instruction executes. This example reflects the modeled hardware-reset assumptions, not a runtime measurement.

- A single value is a concrete recovery; a finite set represents several possible values; `?` indicates an unknown value. Unknown does **not** mean disabled.
- The same static address may appear in multiple function contexts with different interrupt states. Preserve context IDs and provenance when consuming the JSON. Historical worklist contexts may also appear; evaluation metrics use root-connected final-input observations.
- The report's mask-permitted information is not a full preemption decision. Always interpret it alongside the model assumptions and diagnostic notes.

To inspect the actual evaluation without installing IDA or obtaining any firmware, extract the recorded reports:

```bash
python -m zipfile -e evaluation/raw_results.zip evaluation/reproduction
```

The example above is found in `evaluation/reproduction/native/P2IM.Drone_frozen.txt`.

### Troubleshooting

| Status or problem | What to check |
| --- | --- |
| Missing inputs | Confirm that the ELF and capture exist next to each other and that the complete filenames match. |
| Configuration mismatch or unsupported device | Confirm the actual device and settings against the inventory and supported profiles; do not substitute an unrelated profile to pass validation. |
| Preflight failed | Check vector discovery, the ELF/capture match and whether the initial MSP lies within supported SRAM. |
| Analysis budget exceeded / wall clock timeout | Inspect the batch and runtime logs. Do not treat an unfinished run as a completed evaluation. |
| Completed but little recovered | Check reachability, unresolved calls, unknown aliases and widening diagnostics. Completion alone does not establish useful application-level analysis or correctness. |

The standalone engine lives in `analyzer/irq_analysis_core.py`; `analyzer/analyze_firmware.py` coordinates the analysis pipeline. `ida_capture/` contains the IDA collection adapter, and `run_batch.py` validates and analyzes known evaluation targets.

## Tested results

The final untuned configuration was evaluated on 19 eligible real-world firmware targets. Eight produced usable application-level results; eleven exceeded the 60-minute evaluator budget. Four other attempted targets were excluded from the eligible set because they failed to establish meaningful reset-to-application analysis or failed input/reset verification.

The recovery columns show the percentage of evaluated observations with a concrete value, plus any additional finite-set recovery. The remainder is unknown. Unevaluated instructions are excluded from the denominator.

| Firmware | PRIMASK | BASEPRI | NVIC enable | NVIC priority | Audited agreement | Runtime (min) |
|:--|--:|--:|--:|--:|--:|--:|
| Robot | 99.11% | 99.11% | 20.43% | 20.43% | 100% | 1.09 |
| Drone | 26.32% + 72.97% set | 99.29% | 4.98% | 4.98% | 100% | 53.80 |
| Reflow Oven | 28.47% | 28.47% | 9.77% | 9.77% | 100% | 9.40 |
| Soldering Iron | 70.35% | 71.97% + 0.33% set | 1.33% | 1.27% | 100% | 8.34 |
| Heat Press | 95.93% | 95.93% | 2.06% | 2.06% | 100% | 2.65 |
| STM32 Sine | 23.72% | 23.72% | 5.16% | 5.16% | 100% | 11.91 |
| NXP HTTP | 32.92% | 99.89% | 0.03% | 0.03% | 100% | 8.61 |
| MIDI Synthesizer | 97.92% | 97.92% | 5.22% | 4.77% | 100% | 3.23 |

**Audited agreement is not global accuracy.** Independent reference checks found no contradictions among selected non-unknown recoveries. A finite set is compatible when it includes the expected value; unknowns are inconclusive. Audit depth varies by firmware, and the checks are not independent runtime trials.

CPU interrupt masks were generally easier to recover than NVIC fields. Runtime-dependent values, unresolved memory addresses, incomplete control flow and bounded contexts can limit specificity and correctness. A hybrid static-dynamic approach may help refine uncertain states, but is outside this implementation.

The [evaluation documentation](evaluation/README.md) links the upstream firmware repositories, defines the metrics and lists the archived outputs, audit scripts and target dispositions. See [recovery_results.csv](evaluation/recovery_results.csv) for exact counts and [firmware_inventory.csv](evaluation/firmware_inventory.csv) for input identities and hardware settings.

Third-party firmware and IDA captures are not included because redistribution permissions have not been verified. Obtain authorized matching inputs using the source links. The original Robot input and capture are unavailable in the recorded archive; its report is included.

## Documentation

- [Architecture and modeling assumptions](docs/architecture.md)
- [Usage and reproducibility](docs/usage.md)
- [Hardware profiles](docs/hardware_profiles.md)
- [Evaluation materials and firmware source links](evaluation/README.md)
- [Related research](docs/references.md)
- [Final project presentation](docs/Final_Presentation.pdf)
