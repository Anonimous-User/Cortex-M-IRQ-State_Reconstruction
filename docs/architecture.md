# Architecture and modeling assumptions

## Input and normalization

IDA Pro supplies decoded instructions, operand information, functions, references and bytes. The capture adapter normalizes ARM Thumb instructions, including conditional execution and control-flow information, and identifies the reset handler and external interrupt handler roots from a recovered vector table. The standalone evaluator reconstructs normalized functions and validates selected captured bytes against the matching ELF before running absolute sparse-memory analysis.

The hardware profile specifies main SRAM and flash bounds, vector base, implemented external IRQ count, implemented priority width, and memory mapping assumptions. PRIGROUP is supplied in the capture configuration; some values in the evaluation are provisional reset assumptions rather than verified runtime values.

## Analysis pipeline

1. **Preprocessing.** Constant propagation and dependency information help identify address relationships and relevant inputs. Backward register liveness, memory-effect summaries and sparse SRAM slot selection reduce retained program state. The tool checks modeled stores for interrupt effects independently from its decision to retain ordinary memory values.
2. **Initialization.** A supported architectural reset initializes PRIMASK and BASEPRI to zero, external NVIC enables to disabled, raw priorities to zero and the initial MSP from the validated vector table. Independent ISR roots have unknown incoming IRQ configuration and may lack an absolute SP.
3. **Instruction evaluation.** Abstract values include constants, bounded sets and unknown values. Register arithmetic, flags, branch conditions, loads, stores and modeled special-register instructions propagate state. Unknown branch conditions can retain both possible successors. Values may widen when limits are reached.
4. **Memory reasoning.** Stores that can address modeled NVIC registers update their enable or priority effects when possible. Unresolved stores whose destination cannot be proven disjoint from NVIC may invalidate recovered facts. A separate sparse memory model retains selected SRAM contents and valid stack-relative facts. Proven stack provenance can rule out NVIC aliasing without an exact absolute address.
5. **Function contexts.** Calls are evaluated using their relevant abstract input state, and cached equivalent contexts avoid traversing the function again. When context capacity is reached, overflow inputs generalize. Changed input states invalidate dependent cached results for reevaluation so stale observations are not reused. Returned states continue along caller control flow.
6. **Loops.** A selective policy traverses eligible deterministic, call-free single-entry cycles while branch outcomes are determined. It tracks the traversal state separately from joins used for reporting. Ambiguous loops and bounded traversal failures fall back to fixed-point evaluation; loop bounds are not generally solved algebraically.
7. **Export.** Pre-instruction IRQ-state observations are emitted with function/instance provenance, abstract alternatives, diagnostics and coverage statistics. Recovery percentages are calculated over root-connected final-input observations.

## Frozen configuration

| Parameter | Value |
| --- | ---: |
| Contexts per function | 64 |
| Finite-value set cap | 32 |
| Correlated alternatives cap | 32 |
| Selected SRAM slot cap | 128 |
| Deterministic loop iterations | 4096 |
| Deterministic loop steps | 100000 |
| Context restarts | 512 |
| Evaluation time budget per sample | 3600 s |

The final untuned mode uses the IRQ relevance evaluator, selective deterministic loops and stack provenance. Broad SRAM retention, NVIC overflow partitioning, firmware-specific demand hints and precision-guided refinement are not enabled. Optional analysis modes remain in the implementation, but the repository documents only the final untuned configuration used for the evaluation.

## Modeling caveats

- CPU-side configuration is not complete interrupt scheduling. Peripheral interrupt assertions, pending state, active exceptions and asynchronous ISR effects are not fully modeled.
- Not all recovered CFG paths correspond to feasible concrete executions. Conversely, missing edges or unknown targets can omit actual behavior.
- The unresolved call/jump configuration assumes some unresolved effects are ignored, rather than establishing conservative whole-program soundness.
- Device map assumptions matter: a numerical memory boundary is modeled, not independently proved for every runtime pointer. Unknown aliases can cause conservative invalidation.
- The evaluator models a supported subset of the ISA and calling conventions. It is a research prototype, not a complete ARM emulator or vulnerability detector.
