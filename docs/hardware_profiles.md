# Supported hardware profiles

These are the frozen evaluator's configured main-memory windows (start inclusive, end exclusive), vector bases and IRQ field widths. They are assumptions for analysis, not a complete MCU memory map. Validate the exact device and vector base in IDA before running.

| Profile | Main SRAM | Vector base | External IRQs | Priority bits |
| --- | --- | ---: | ---: | ---: |
| `STM32F103RB` | `0x20000000` - `0x20005000` | `0x08000000` | 43 | 4 |
| `STM32F446RE` | `0x20000000` - `0x20020000` | `0x08000000` | 97 | 4 |
| `MAX32600` | `0x20000000` - `0x20008000` | `0x00000000` | 47 | 3 |
| `STM32F103RB_SINE` | `0x20000000` - `0x20005000` | `0x08001000` | 43 | 4 |
| `STM32F469` | `0x20000000` - `0x20050000` | `0x08000000` | 93 | 4 |
| `STM32F401RE` | `0x20000000` - `0x20018000` | `0x08000000` | 85 | 4 |
| `STM32L152RE` | `0x20000000` - `0x20014000` | `0x08000000` | 57 | 4 |
| `STM32F103RE` | `0x20000000` - `0x20010000` | `0x08000000` | 60 | 4 |
| `STM32F429ZI` | `0x20000000` - `0x20030000` | `0x08000000` | 91 | 4 |
| `SAM3X8E` | `0x20070000` - `0x20088000` | `0x00080000` | 45 | 4 |
| `MK64FN1M0` | `0x1FFF0000` - `0x20030000` | `0x00000000` | 86 | 4 |

## Important assumptions

- **STM32F103RB:** Original frozen map and graph classification retained.
- **STM32F446RE:** 128 KiB main SRAM; backup SRAM not tracked.
- **MAX32600:** 47 external vector positions (IRQ 0..46), 3 priority bits. RAM vector relocation and indirect reset jump not resolved by frozen root/CFG policy.
- **STM32F103RB_SINE:** Native map with application vector table offset; assumes architectural reset at application entry, not inherited bootloader state. Device variant provisional.
- **STM32F469:** Main SRAM only; CCM not tracked; out-of-map stores conservative.
- **STM32F401RE:** Main SRAM only.
- **STM32L152RE:** Main SRAM; EEPROM and other unmodeled regions conservative.
- **STM32F429ZI:** Main SRAM only; CCM and backup RAM not tracked; out-of-map stores conservative.
- **SAM3X8E:** Contiguous linker SRAM window; other SRAM mirror addresses and SRAM bit-band writes conservatively clear retained memory. No alias-value reconstruction.
- **MK64FN1M0:** Lower and upper SRAM included. Bit-band effects not assumed exact; conservative fallback.

The IRQ count is the number of modeled external IRQ positions (including reserved positions covered by the profile), not the number of configured/used handlers. PRIGROUP is target-specific and provided by the capture. Some recorded PRIGROUP values use a provisional reset assumption. See the [firmware inventory](../evaluation/firmware_inventory.csv).

The capture script proposes final-batch defaults for a subset of exact filenames; for all other targets verify and enter the actual counts, width and grouping instead of relying on defaults. A mismatched profile is not a valid evaluation.
