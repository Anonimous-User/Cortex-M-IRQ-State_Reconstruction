"""Run in IDA via File > Script file. Uses the bundled ida_firmware_adapter.py.
Exports decoded instruction/CFG data without running analysis or adding comments.
"""
import importlib.util
import json
import os
import sys
import idaapi
import ida_kernwin
import ida_ua
import ida_idp
import ida_lines
import ida_bytes
import idautils
import idc


def clean(s):
    return ida_lines.tag_remove(s or "")


def reg_name(n):
    try:
        return ida_idp.get_reg_name(n, 4)
    except Exception:
        return None


def main():
    src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ida_firmware_adapter.py")
    name = "irq_adapter_diagnostic_target"
    spec = importlib.util.spec_from_file_location(name, src)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    # Capture settings only; this does not change evaluator semantics or SRAM bounds.
    defaults = {
        'MIDI-Synthesizer.elf': (91, 4, 0),
        'GPS-Receiver.elf': (43, 4, 3),
        'Stepper-Motor.elf': (97, 4, 3),
        'Pretender.max32_rf_door_lock.elf': (47, 3, 0),
        'Pretender.max32_thermostat.elf': (47, 3, 0),
    }
    default_irq, default_bits, default_group = defaults.get(idc.get_root_filename(), (43,4,3))
    irq_count = ida_kernwin.ask_long(default_irq, "External IRQ count (highest IRQ number + 1)")
    if irq_count is None: return
    prio_bits = ida_kernwin.ask_long(default_bits, "Implemented NVIC priority bits")
    if prio_bits is None: return
    prigroup = ida_kernwin.ask_long(default_group, "PRIGROUP (verify against firmware)")
    if prigroup is None: return
    # Explicit vector locations for the seven selected ELF files. Do not rebase.
    vector_bases = {
        'MIDI-Synthesizer.elf': 0x08000000,
        'GPS-Receiver.elf': 0x08000000,
        'Stepper-Motor.elf': 0x08000000,
        'Pretender.max32_rf_door_lock.elf': 0x00000000,
        'Pretender.max32_thermostat.elf': 0x00000000,
        'stm32_sine.elf': 0x08001000,
        'nxp_lwip_http.elf': 0x00000000,
        'stm32_udp_echo_server.elf': 0x08000000,
        'stm32_tcp_echo_server.elf': 0x08000000,
        'st-plc.elf': 0x08000000,
        'XML_Parser.elf': 0x08000000,
        'uEmu.GPSTracker.elf': 0x00080000,
    }
    base = vector_bases.get(idc.get_root_filename())
    print('IRQ capture vector base: ' + (hex(base) if base is not None else 'auto'))
    mod.CONFIG.update(irq_count=irq_count, prio_bits=prio_bits, prigroup=prigroup,
                      vtor_fallback=base, mode="absolute")
    mod.validate_configuration(mod.CONFIG)
    captured, reset, handlers, root_notes, metadata = mod.extract_ida_firmware()
    if not captured:
        raise RuntimeError("No normalized functions captured")
    data = {"ida_version": idaapi.get_kernel_version(),
            "input": idc.get_root_filename(), "functions": [],
            "configuration": mod.CONFIG,
            "reset_name": reset, "isr_names": list(handlers),
            "root_notes": root_notes, "metadata": metadata}
    for fn in sorted(captured.values(), key=lambda f: f.entry):
        f = {"name": fn.name, "entry": fn.entry, "isr": fn.isr, "instructions": []}
        for ea in sorted(fn.insns):
            ins = fn.insns[ea]
            decoded = ida_ua.insn_t()
            n = ida_ua.decode_insn(decoded, ea)
            raw = []
            if n:
                for j in range(8):
                    op = decoded.ops[j]
                    if op.type == ida_ua.o_void:
                        break
                    o = {"text": clean(idc.print_operand(ea, j))}
                    for attr in ("type", "dtype", "reg", "phrase", "addr", "value", "specval", "specflag1", "specflag2", "specflag3", "specflag4", "flags"):
                        if hasattr(op, attr):
                            o[attr] = int(getattr(op, attr))
                    o["reg_name"] = reg_name(op.reg)
                    raw.append(o)
            code = ida_bytes.get_bytes(ea, ins.size)
            f["instructions"].append({"ea": ea, "hex_ea": hex(ea), "bytes": code.hex() if code else None,
                "ida_mnemonic": idc.print_insn_mnem(ea), "ida_text": clean(idc.generate_disasm_line(ea, 0)),
                "auxpref": int(decoded.auxpref) if n else None, "itype": int(decoded.itype) if n else None,
                "raw_operands": raw, "code_refs": list(idautils.CodeRefsFrom(ea, True)),
                "mn": ins.mn, "ops": ins.ops, "cond": ins.cond, "succs": ins.succs,
                "is_call": ins.is_call, "callee": ins.callee, "is_return": ins.is_return, "flow_note": ins.flow_note})
        data["functions"].append(f)
    path = os.path.splitext(idc.get_idb_path())[0] + "_adapter_debug.json"
    with open(path, "w", encoding="utf-8") as out:
        json.dump(data, out, indent=2)
    print("IRQ adapter diagnostic: wrote " + path)

if __name__ == "__main__":
    main()
