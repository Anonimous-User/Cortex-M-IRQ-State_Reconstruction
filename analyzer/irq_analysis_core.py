"""IRQ analysis core — Cortex-M static interrupt-state reconstruction.

Production uses bounded context-specific CFG evaluation, with compact fixed-effect
leaf templates, correlated alternatives, and on-demand callee evaluation.
The standalone workflow invokes this engine through analyze_firmware.py.

Absolute mode: validated reset vector starts with hardware-reset mask/NVIC state;
external ISR and configured additional roots start with unknown masks/NVIC. No
asynchronous interrupt propagation or full preemption query is attempted.
Relative mode (or no valid roots): independently request unknown-entry roots.
Unreached functions in absolute mode are listed, not assigned fictitious states.

Ordinary unavailable/recursive calls assume return with configurable interrupt effects;
configured mask_neutrals preserve masks and NVIC but clobber ABI caller-saved
registers. Unresolved jumps and analyzed calls without recovered returns stop
that path. Known branch conditions are evaluated; unknown conditions are not solved. Fixed AIRCR grouping, privileged
execution, AAPCS calling convention, successful STREX, bounded register/stack
tracking, and incomplete CFG recovery remain limitations. No general memory
model, asynchronous ISR effects, or arbitrary indirect-target discovery.

The text report uses pre-instruction states and instance-specific provenance.
Public snapshot query API, sparse JSON export and context-aware IDA comments.
"""

import os
import re
import json
import copy
from contextlib import contextmanager
from collections.abc import Mapping

try:                      # present inside IDA only; offline tests run without it
    import idaapi
    _PLUGIN_BASE = idaapi.plugin_t
    _PLUGIN_KEEP = idaapi.PLUGIN_KEEP
except ImportError:
    idaapi = None
    _PLUGIN_BASE = object
    _PLUGIN_KEEP = 0

# Offline experimental extensions are explicitly enabled by the D6 runner.
# Normal IDA/API use remains the 6G.5 behavior.
_D6_INSTRUCTIONS = False
_D6_MEMORY = None
_D63_LIVENESS = None
_P23_STACK = None

CONFIG = {
    "prigroup": 3,          # fixed AIRCR.PRIGROUP (0..7); 3 = all 4 bits preemption
    "prio_bits": 4,         # implemented priority bits (STM32F103: 4)
    "irq_count": 60,        # number of implemented external IRQs
    "max_alternatives": 32,  # bounded correlated alternatives per program point
    "max_set": 32,          # general register alternative limit
    "max_symbolic_set": 8,  # symbolic mask/priority alternative limit
    "max_expr_nodes": 64,  # bound symbolic expression growth
    "vtor_fallback": None,  # None = lowest loaded segment start; verify for target firmware
    "mode": "absolute",     # "absolute" = vector roots; "relative" = unknown-entry roots
    "entry_functions": [], # optional additional roots by IDA function name; unknown entry
    "max_contexts": 32,    # per function, including generalized overflow
    "max_restarts": 512,   # fail explicitly if generalized entries do not stabilize
    # Functions assumed to leave PRIMASK/BASEPRI AND NVIC unchanged. __libc_init_array
    # runs C/C++ constructors through function pointers that static analysis
    # cannot see, so it would otherwise make everything after it unresolved.
    "mask_neutral": ["__libc_init_array"],
    # B1: preserve interrupt configuration by default, with explicit warnings.
    "unresolved_call_effects": "ignore",  # ignore | unresolved
    "recursive_call_effects": "unresolved",  # previous recursion policy
    "exception_effects": "ignore",  # ignore | unresolved
    "unresolved_jump_effects": "ignore",  # annotation for excluded unknown edges only
    "neutral_svc_immediates": [],
    "ida_comments": True,
    "comment_mode": "changes",  # changes | relevant | all (IDA display only)
    "comment_context_limit": 4,
    "verbose_report": False,
    "nvic_show_primask": True,   # show "NVIC: {} (PRIMASK)" while PRIMASK is definitely 1
}

# ============================================================================
# CORE: values and sets
# ============================================================================
# value = ('c', n) | ('entry', 'PRIMASK'|'BASEPRI') | ('after', funcname)
#       | ('arg', 'r0'..'r3') | ('unres', reason)
#       | ('x', op, a, b)   expression over arguments, e.g. 1 << (arg(r0) & 31);
#                           constants fold, call sites substitute their own values

PRIMASK = "PRIMASK"
BASEPRI = "BASEPRI"
SPECIAL_NAMES = ("PRIMASK", "BASEPRI", "BASEPRI_MAX", "FAULTMASK",
                 "CONTROL", "MSP", "PSP", "APSR", "IPSR", "EPSR", "XPSR",
                 "IAPSR", "EAPSR", "IEPSR")
CALL_CLOBBERED = (0, 1, 2, 3, 12, 14)


def C(n):
    return ("c", n & 0xFFFFFFFF)


def basepri_mask():
    return (0xFF << (8 - CONFIG["prio_bits"])) & 0xFF


def fmt_val(field, v):
    k = v[0]
    if k == "c":
        return str(v[1]) if field == PRIMASK else "0x%02X" % v[1]
    if k == "entry":
        return "entry(%s)" % v[1]
    if k == "after":
        return "after_call(%s)" % v[1]
    if k == "arg":
        return "arg(%s)" % v[1]
    if k == "x":
        return fmt_expr(v)
    return "unresolved(%s)" % v[1]


def fmt_set(field, s):
    items = sorted(fmt_val(field, v) for v in s)
    return items[0] if len(items) == 1 else "{" + "|".join(items) + "}"


# Distinct diagnostic reasons do not denote distinct unknown values.
# Keep a singleton reason for reporting; merging different possibilities
# that include an unknown (or exceed a bound) yields an absorbing top.
VALUE_TOP = ("unres", "merged or widened values")


def _bounded_field_set(s, max_concrete):
    s = frozenset(s)
    if len(s) == 1 and next(iter(s))[0] == "unres":
        return s
    if any(v[0] == "unres" for v in s):
        return frozenset([VALUE_TOP])
    concrete = sum(v[0] == "c" for v in s)
    if concrete > max_concrete or len(s) - concrete > CONFIG["max_symbolic_set"]:
        return frozenset([VALUE_TOP])
    return s


def normalize(field, s):
    """Keep possible hardware mask values; eligibility is interpreted later."""
    return _bounded_field_set(s, 2 if field == PRIMASK else 1 << CONFIG["prio_bits"])


def _members(v):
    return set(v[1]) if v[0] == "anyof" else set([v])


def value_from_members(members, limit=None):
    """Pack concrete alternatives, or retain one identical symbolic value.

    Mixed symbolic alternatives are deliberately widened rather than passed
    to address/effect code that cannot interpret them safely yet.
    """
    members = frozenset(members)
    if len(members) == 1:
        return next(iter(members))
    if limit is None:
        limit = CONFIG["max_set"]
    if members and len(members) <= limit and all(v[0] == "c" for v in members):
        return ("anyof", members)
    return VALUE_TOP


def join_value(a, b):
    if a == b:
        return a
    return value_from_members(_members(a) | _members(b))


def read_mask(s):
    # A mask itself has a small finite domain. MRS may retain all concrete
    # possibilities, even when the general-purpose join limit is smaller.
    if any(v[0] == "after" for v in s):
        return VALUE_TOP
    return value_from_members(s, max(CONFIG["max_set"], 1 << CONFIG["prio_bits"]))


def to_mask_value(field, v):
    """Turn a register value into a value for the given mask field."""
    k = v[0]
    if k == "c":
        n = v[1]
        return C(n & 1) if field == PRIMASK else C(n & basepri_mask())
    if k == "entry":
        if v[1] == field:
            return v
        return ("unres", "value of entry(%s) written to %s" % (v[1], field))
    if k in ("arg", "x"):
        return mk_expr("and", v, C(1 if field == PRIMASK else basepri_mask()))
    return ("unres", "msr source: %s" % (v[1] if k == "unres" else k))


def mask_values(field, v):
    """Mask values a register value v can write to the given field. A register
    can hold ('anyof', members): the different constants its callers pass."""
    if v[0] == "anyof":
        out = []
        for m in v[1]:
            out.extend(mask_values(field, m))
        return out
    return [to_mask_value(field, v)]


def apply_basepri_max(old_set, nv):
    """BASEPRI_MAX writes only if the new value is non-zero and more urgent
    (lower) than the current one, or the current one is 0."""
    return {mk_expr("basepri_max", o, nv) for o in old_set}


# ============================================================================
# CORE: state
# ============================================================================
class State(object):
    """p, b: mask value sets. regs: register -> value. mem: stack slot (offset
    from the SP at function entry) -> value; only word stores through SP- or
    frame-pointer-relative addresses are tracked."""
    __slots__ = ("p", "b", "regs", "mem", "nv", "fx", "flags")

    def __init__(self, p, b, regs, mem=None, nv=None, fx=None, flags=(None,)*4):
        self.p = p
        self.b = b
        self.regs = regs
        self.mem = mem if mem is not None else {}
        self.nv = nv if nv is not None else nv_rel_default()
        # fx: symbolic NVIC writes whose address or value still depends on the
        # function's arguments: (ea, addr, val, size) -> True if on every path
        self.fx = fx if fx is not None else {}
        self.flags = flags  # N,Z,C,V; None is unknown

    def key(self):
        return (self.p, self.b, tuple(sorted(self.regs.items())),
                tuple(sorted(self.mem.items())),
                tuple(sorted(((str(k), v) for k, v in self.nv.items()), key=lambda kv: kv[0])),
                tuple(sorted(self.fx.items(), key=repr)), self.flags)

    def mask_key(self):
        return (self.p, self.b)


def join_regs(a, b):
    out = {}
    for r in set(a) | set(b):
        # Missing information is unknown, not a concrete alternative.
        out[r] = join_value(a[r], b[r]) if r in a and r in b else VALUE_TOP
    return out


def join_mem(a, b):
    # Only identical slot boundaries/widths can be merged. Missing or
    # overlapping-but-differently-sized slots must not be reconstructed.
    return {k: join_value(a[k], b[k]) for k in a.keys() & b.keys()}


def join_fx(a, b):
    """A symbolic NVIC write stays definite only if it happened on both paths."""
    return dict((k, bool(a.get(k, False) and b.get(k, False))) for k in set(a) | set(b))


def join_state(x, y):
    return State(normalize(PRIMASK, x.p | y.p), normalize(BASEPRI, x.b | y.b),
                 join_regs(x.regs, y.regs), join_mem(x.mem, y.mem), join_nv(x.nv, y.nv),
                 join_fx(x.fx, y.fx), tuple(a if a == b else None for a,b in zip(x.flags,y.flags)))


def initial_state(isr=False):
    p = frozenset([C(0)]) if isr else frozenset([("entry", PRIMASK)])
    b = frozenset([("entry", BASEPRI)])
    regs = dict((i, ("arg", "r%d" % i)) for i in range(4))
    regs[13] = ("sp", 0)          # SP at entry; ('sp', k) = entry SP + k
    return State(p, b, regs, {}, nv_rel_default())


# ============================================================================
# CORE: NVIC state (Stage 3)
# ============================================================================
# nv: dict irq -> (enable_set, priority_set), plus the key "rest" for every IRQ
# not listed. enable_set is a subset of {"on", "off", "entry"}; priority_set
# holds values ('c', n) | ('entry', 'NVIC') | ('unres', reason). "entry" means
# "as at the start of this function" (relative mode); absolute mode starts from
# the reset state (everything disabled, priority 0).
SCS_LO = 0xE000E000
SCS_HI = 0xE000EFFF
ISER0 = 0xE000E100
ICER0 = 0xE000E180
IPR0 = 0xE000E400
NV_ENTRY_PRIO = ("entry", "NVIC")


def nv_rel_default():
    return {"rest": (frozenset(["entry"]), frozenset([NV_ENTRY_PRIO]))}


def nv_reset_state():
    return {"rest": (frozenset(["off"]), frozenset([C(0)]))}


def nv_get(nv, irq):
    return nv.get(irq, nv["rest"])


def _canon(nv):
    """Drop per-IRQ entries identical to 'rest' so equal states compare equal."""
    return dict((k, v) for k, v in nv.items() if k == "rest" or v != nv["rest"])


def norm_prio(s):
    return _bounded_field_set(s, 1 << CONFIG["prio_bits"])


def join_nv(a, b):
    out = {}
    for k in set(a) | set(b):
        ea, pa = a.get(k, a["rest"])
        eb, pb = b.get(k, b["rest"])
        out[k] = (ea | eb, norm_prio(pa | pb))
    return _canon(out)


def _subst_en(ce, ee):
    out = set()
    for v in ce:
        if v == "entry":
            out |= set(ee)
        else:
            out.add(v)
    return frozenset(out)


def _subst_pr(cp, ep):
    out = set()
    for v in cp:
        if v == NV_ENTRY_PRIO:
            out |= set(ep)
        else:
            out.add(v)
    return norm_prio(out)


def subst_nv(callee, cur):
    """Apply a callee's NVIC changes (relative to its entry) to the caller's
    state at the call site."""
    out = {}
    for k in set(callee) | set(cur):
        ce, cp = callee.get(k, callee["rest"])
        ee, ep = cur.get(k, cur["rest"])
        out[k] = (_subst_en(ce, ee), _subst_pr(cp, ep))
    return _canon(out)


def nv_unknown(nv, reason):
    """A call we cannot see into: every IRQ may have been enabled or disabled
    and its priority changed."""
    out = {}
    for k in set(nv) | set(range(CONFIG["irq_count"])):
        en, pr = nv_get(nv, k) if k != "rest" else nv["rest"]
        out[k] = (frozenset(en) | frozenset(["on", "off"]), frozenset([("unres", reason)]))
    out["rest"] = (nv["rest"][0] | frozenset(["on", "off"]), frozenset([("unres", reason)]))
    return _canon(out)


def _bit_states(consts, i):
    if consts is None:
        return set([0, 1])
    return set((c >> i) & 1 for c in consts)


def nvic_store(nv, addr, v, size, ctx, ea, quiet=False):
    """A store of value v (size bytes) to the constant SCS address addr.
    quiet: the store is only a possible one (symbolic effect on one path), so
    notes about unmodelled registers (VTOR, AIRCR, SHPR) are left out."""
    n_irq = CONFIG["irq_count"]
    nv = dict(nv)
    if v[0] == "c":
        consts = [v[1]]
    elif v[0] == "anyof" and all(m[0] == "c" for m in v[1]):
        consts = [m[1] for m in v[1]]
    else:
        consts = None
    if ISER0 <= addr < ICER0 + 0x80:
        on = addr < ICER0
        off = addr - (ISER0 if on else ICER0)
        if consts is None:
            ctx.note(ea, "NVIC %s written with an unresolved value: the IRQs it covers are "
                         "possibly changed" % ("ISER" if on else "ICER"))
        new = frozenset(["on" if on else "off"])
        for i in range(size * 8):
            irq = off * 8 + i
            if irq >= n_irq:
                continue
            st = _bit_states(consts, i)
            if st == set([0]):
                continue
            en, pr = nv_get(nv, irq)
            nv[irq] = (new if st == set([1]) else frozenset(en) | new, pr)
    elif IPR0 <= addr < IPR0 + 0x100:
        if consts is None:
            ctx.note(ea, "NVIC priority written with an unresolved value: priority unknown")
        for j in range(size):
            irq = addr - IPR0 + j
            if irq >= n_irq:
                continue
            en, pr = nv_get(nv, irq)
            if consts is None:
                vals = [("unres", "priority written from an unresolved value")]
            else:
                vals = [C(((c >> (8 * j)) & 0xFF) & basepri_mask()) for c in consts]
            nv[irq] = (en, norm_prio(vals))
    elif quiet:
        pass
    elif addr == 0xE000ED08:
        ctx.note(ea, "VTOR written: the vector table may move (not modelled)")
    elif addr == 0xE000ED0C:
        ctx.note(ea, "AIRCR written: dynamic priority grouping not modelled; fixed PRIGROUP=%d assumed" % CONFIG["prigroup"])
    elif 0xE000ED18 <= addr <= 0xE000ED23:
        ctx.note(ea, "system handler priority (SHPR) written (not modelled)")
    return _canon(nv)


def nvic_store_near(nv, base, ctx, ea):
    """An unbounded offset does not prove membership in the base region."""
    ctx.note(ea, "unbounded computed store destination: NVIC may change")
    return nv_unknown(nv, "unknown store address")


def subpriority_bits():
    """Implemented subpriority bits for fixed AIRCR.PRIGROUP (CMSIS split)."""
    bits, group = CONFIG["prio_bits"], CONFIG["prigroup"]
    if type(bits) is not int or not 1 <= bits <= 8 or type(group) is not int or not 0 <= group <= 7:
        raise ValueError("prio_bits must be 1..8 and prigroup must be 0..7")
    return max(0, bits + group - 7)


def group_priority(priority):
    """Raw aligned 8-bit group priority; lower numbers have higher urgency."""
    return priority & basepri_mask() & (0xFF << (8 - CONFIG["prio_bits"] + subpriority_bits()))


def can_pass(bset, prset):
    """Could an IRQ pass BASEPRI under the fixed configured grouping?
    Raw zero disables BASEPRI; a nonzero threshold in group zero masks all
    configurable priorities. Raw stored mask values are not changed here.
    """
    for bv in bset:
        if bv[0] != "c" or bv[1] == 0:
            return True
        threshold = group_priority(bv[1])
        for pv in prset:
            if (pv[0] != "c" and threshold > 0) or (pv[0] == "c" and group_priority(pv[1]) < threshold):
                return True
    return False


def nvic_load(nv, addr, size, signed=False):
    """Bounded little-endian readback from modeled NVIC fields only.
    Entry-dependent fields remain unresolved. Unknown concrete fields can
    range over their hardware domain, subject to the existing value cap.
    Never enumerate beyond the cap; no cross-field correlation is invented.
    """
    if size not in (1, 2, 4) or addr % size:
        return VALUE_TOP
    n = CONFIG["irq_count"]
    en_bytes = ((n + 31) // 32) * 4
    pr_bytes = ((n + 3) // 4) * 4
    fields = []
    for base in (ISER0, ICER0):
        if base <= addr and addr + size <= base + en_bytes:
            for bit in range(size * 8):
                irq = (addr - base) * 8 + bit
                en = nv_get(nv, irq)[0] if irq < n else frozenset(["off"])
                if not en or not en <= {"on", "off"}:
                    return VALUE_TOP
                fields.append(tuple((v == "on") << bit for v in en))
            break
    else:
        if not IPR0 <= addr or addr + size > IPR0 + pr_bytes:
            return VALUE_TOP
        for j in range(size):
            irq = addr - IPR0 + j
            pr = nv_get(nv, irq)[1] if irq < n else frozenset([C(0)])
            if not pr or any(v[0] not in ("c", "unres") for v in pr):
                return VALUE_TOP
            if any(v[0] == "unres" for v in pr):
                vals = range(0, 256, 1 << (8 - CONFIG["prio_bits"]))
            else:
                vals = {v[1] & basepri_mask() for v in pr}
            fields.append(tuple(v << (8 * j) for v in vals))
    values = {0}
    for choices in fields:
        # The fields occupy disjoint bit positions, so cardinalities multiply.
        if len(values) * len(choices) > CONFIG["max_set"]:
            return VALUE_TOP
        values = {a | b for a in values for b in choices}
    if signed and size < 4:
        sign = 1 << (8 * size - 1)
        values = {v - 2 * sign if v & sign else v for v in values}
    return value_from_members(C(v) for v in values)


def fmt_prio(pr):
    out = []
    for v in sorted(pr):
        out.append("0x%02X" % v[1] if v[0] == "c" else ("entry" if v[0] == "entry" else "?"))
    return "|".join(out)


def nvic_tag(st, absolute):
    nv = st.nv
    rest_en, rest_pr = nv["rest"]
    if absolute:
        if CONFIG["nvic_show_primask"] and st.p == frozenset([C(1)]):
            return "NVIC: {} (PRIMASK)"
        if (any(i not in nv for i in range(CONFIG["irq_count"])) and
                ("on" in rest_en or "entry" in rest_en) and can_pass(st.b, rest_pr)):
            reason = next((v[1] for v in rest_pr if v[0] == "unres"), "unresolved NVIC write")
            details = ["%d:%s@%s%s" % (i, "|".join(sorted(nv[i][0])), fmt_prio(nv[i][1]),
                        " (BASEPRI blocked)" if not can_pass(st.b, nv[i][1]) else "")
                       for i in sorted(k for k in nv if k != "rest" and 0 <= k < CONFIG["irq_count"])]
            if details:
                return "NVIC: all other IRQs possibly enabled (%s); explicit {%s}" % (reason, ", ".join(details))
            return "NVIC: all IRQs possibly enabled (%s)" % reason
        items = []
        for irq in sorted(k for k in nv if k != "rest" and 0 <= k < CONFIG["irq_count"]):
            en, pr = nv[irq]
            if "on" not in en or not can_pass(st.b, pr):
                continue
            items.append("%s%d(%s)" % ("?" if "off" in en else "", irq, fmt_prio(pr)))
        return "NVIC: {%s}" % ", ".join(items)
    items = []
    for irq in sorted(k for k in nv if k != "rest" and 0 <= k < CONFIG["irq_count"]):
        en, pr = nv[irq]
        items.append("%d:%s%s" % (irq, "|".join(sorted(en)),
                                  "" if pr == frozenset([NV_ENTRY_PRIO]) else "@" + fmt_prio(pr)))
    extra = " + all other IRQs possibly changed" if (nv["rest"] != nv_rel_default()["rest"] and any(i not in nv for i in range(CONFIG["irq_count"]))) else ""
    if st.fx:
        extra += " + %d argument-dependent NVIC write(s)" % len(st.fx)
    if not items and not extra:
        return "NVIC: entry"
    return "NVIC: entry + {%s}%s" % (", ".join(items), extra)


# ============================================================================
# CORE: instructions and functions
# ============================================================================
CONDS = ("eq", "ne", "cs", "hs", "cc", "lo", "mi", "pl", "vs", "vc",
         "hi", "ls", "ge", "lt", "gt", "le", "al")
BINOPS = ("add", "adds", "addw", "sub", "subs", "subw", "orr", "orrs", "and",
          "ands", "eor", "eors", "lsl", "lsls", "lsr", "lsrs", "bic", "bics", "asr", "asrs")
NO_WRITE = set(["str", "strb", "strh", "strd", "stm", "stmia", "stmdb", "stmfd",
                "push", "cmp", "cmn", "tst", "teq", "cbz", "cbnz", "nop",
                "dmb", "dsb", "isb", "svc", "bkpt", "wfi", "wfe", "sev", "b",
                "bx", "msr", "cpsid", "cpsie"])
ITSET = set(["it"])
for _x in ("t", "e"):
    ITSET.add("it" + _x)
    for _y in ("t", "e"):
        ITSET.add("it" + _x + _y)
        for _z in ("t", "e"):
            ITSET.add("it" + _x + _y + _z)
KNOWN_BASE = (set(BINOPS) | NO_WRITE |
              set(["mov", "movs", "movw", "movt", "mvn", "ldr", "ldrb", "ldrh",
                    "mrs", "bl", "blx", "pop", "ldm", "ldmia", "ldmfd",
                    "ldrsb", "ldrsh", "uxtb", "uxth", "sxtb", "sxth",
                    "ldrd", "ldmdb", "ldmfd", "stmdb", "strex", "strexb", "strexh", "ldrex", "ldrexb", "ldrexh", "umull", "smull", "umlal", "smlal", "tbb", "tbh"]))


_UNPRIVILEGED = {'strt':'str','strbt':'strb','strht':'strh','ldrt':'ldr',
                 'ldrbt':'ldrb','ldrht':'ldrh','ldrsbt':'ldrsb','ldrsht':'ldrsh'}
KNOWN_BASE.update(_UNPRIVILEGED)
NO_WRITE.update(k for k in _UNPRIVILEGED if k.startswith('str'))
NO_WRITE.add('udf')
KNOWN_BASE.add('udf')


def normalize_mnemonic(text, it_left):
    """IDA prints e.g. IT EQ; objdump prints IT. Conditions remain unknown."""
    mn = text.lower().split()[0].split('.')[0]
    cond = it_left > 0
    if cond:
        return strip_cond(mn), True, it_left - 1
    return mn, False, len(mn) - 1 if mn in ITSET else 0


def strip_cond(mn):
    """'moveq' -> 'mov' (only when the remainder is a mnemonic we know)."""
    if len(mn) > 2 and mn[-2:] in CONDS and mn[:-2] in KNOWN_BASE:
        return mn[:-2]
    return mn


class Insn(object):
    """ops: ('reg',n) ('imm',v) ('lit',v) ('special',NAME) ('cpsflags','if')
           ('reglist',[n..]) ('target',ea) ('other',text)"""

    def __init__(self, ea, mn, ops, size=2, text=""):
        self.ea = ea
        self.mn = mn
        self.ops = ops
        self.size = size
        self.text = text
        self.cond = False
        self.succs = []
        self.is_call = False
        self.callee = None
        self.is_return = False
        self.flow_note = None
        self.unresolved_exit = False
        self.branch_target = None
        self.pred_code = None


def mark_unresolved_exit(ins, note):
    ins.unresolved_exit = True
    ins.flow_note = note


def classify_flow(ins, nxt, inside, targets, entry_names):
    """Normalize direct control-flow outcomes shared by IDA and offline adapters.

    inside: set of function instruction addresses; targets: branch/call targets
    excluding ordinary fallthrough where possible; entry_names: address->name.
    Returns True for handled instructions. Unknown transfers retain a diagnostic.
    """
    mn = ins.mn
    fall = [nxt] if nxt in inside else []
    target = next((o[1] for o in ins.ops if o[0] == "target"), None)
    if target is None and targets:
        target = targets[0]
    ins.branch_target = target
    if mn in ("bl", "blx"):
        ins.is_call = True
        # Do not silently choose one of several recovered indirect targets.
        explicit_target = next((o[1] for o in ins.ops if o[0] == "target"), None)
        ins.callee = entry_names.get(target) if explicit_target is not None or len(set(targets)) <= 1 else None
        if explicit_target is None and len(set(targets)) > 1:
            ins.flow_note = "multiple indirect call targets: effects unresolved"
        ins.succs = fall
    elif mn == "b" or (mn.startswith("b") and mn[1:] in CONDS[:-1]) or mn in ("cbz", "cbnz"):
        conditional = ins.cond or mn != "b"
        if target in inside:
            ins.succs = list(dict.fromkeys([target] + (fall if conditional else [])))
        elif target in entry_names and mn not in ("cbz", "cbnz"):
            ins.cond = conditional
            ins.is_call = ins.is_return = True
            ins.callee = entry_names[target]
            ins.succs = fall if conditional else []
            ins.flow_note = "tail call to %s" % ins.callee
        else:
            ins.cond = conditional
            ins.succs = fall if conditional else []
            mark_unresolved_exit(ins, "unresolved branch target: flow stops here if executed")
    elif (mn == "bx" or
          (mn in ("pop", "ldm", "ldmia", "ldmfd", "ldmdb") and
           any(o[0] == "reglist" and 15 in o[1] for o in ins.ops)) or
          (ins.ops and ins.ops[0] == ("reg", 15) and mn not in NO_WRITE) or
          mn in ("tbb", "tbh")):
        # Conventional return idioms; stack-based idioms are an ABI assumption.
        ins.is_return = (
            (mn == "bx" and ins.ops and ins.ops[0] == ("reg", 14)) or
            (mn == "mov" and tuple(ins.ops[:2]) == (("reg", 15), ("reg", 14))) or
            (mn == "ldr" and tuple(ins.ops[:2]) == (("reg", 15), ("memwb", 13, 4, "post"))) or
            ((mn == "pop" or (mn in ("ldm", "ldmia", "ldmfd", "ldmdb") and
                              ins.ops and ins.ops[0] in (("reg", 13), ("regwb", 13)))) and
             any(o[0] == "reglist" and 15 in o[1] for o in ins.ops)))
        ins.is_return = bool(ins.is_return)
        if ins.is_return:
            ins.succs = fall if ins.cond else []
        else:
            # Use targets already recovered by the adapter; do not search for more.
            local = [r for r in targets if r in inside]
            ins.succs = list(dict.fromkeys(local + (fall if ins.cond else [])))
            if not targets or any(r not in inside for r in targets):
                mark_unresolved_exit(ins, "indirect control transfer (%s): flow stops here on unresolved edge" % mn)
    else:
        return False
    return True


class Func(object):
    def __init__(self, name, entry):
        self.name = name
        self.entry = entry
        self.insns = {}       # ea -> Insn
        self.order = []       # eas in address order
        self.isr = False
        self._it_codes = []
        self._it_next = None

    def add(self, ins):
        # IT mask and condition come from decoded text; preserve unknown when
        # unavailable, malformed or noncontiguous. Never guess from a prior IT.
        if ins.ea != self._it_next:
            self._it_codes = []
        if ins.mn in ITSET:
            words = ins.text.lower().strip().split()
            code = words[1].split(',')[0] if len(words)>1 else None
            inv = {'eq':'ne','ne':'eq','cs':'cc','hs':'lo','cc':'cs','lo':'hs','mi':'pl','pl':'mi','vs':'vc','vc':'vs','hi':'ls','ls':'hi','ge':'lt','lt':'ge','gt':'le','le':'gt'}
            self._it_codes = [code]+[code if x=='t' else inv.get(code) for x in ins.mn[2:]] if code in inv else []
        elif self._it_codes:
            code=self._it_codes.pop(0)
            if ins.cond: ins.pred_code=code
        self._it_next=ins.ea+ins.size
        self.insns[ins.ea] = ins
        self.order.append(ins.ea)

    def callees(self):
        return set(i.callee for i in self.insns.values() if i.is_call and i.callee)


class Summary(object):
    """Exit state of a function relative to its entry: mask sets plus the
    value of r0 at return (the return value)."""
    def __init__(self, p, b, r0=None, nv=None, fx=None, kept=(), incomplete=False):
        self.p = p
        self.b = b
        self.incomplete = incomplete  # summary depends on reachable unresolved control flow
        self.kept = frozenset(kept)   # argument registers r0-r3 the function returns unchanged
        self.r0 = r0
        self.nv = nv if nv is not None else nv_rel_default()
        self.fx = fx if fx is not None else {}   # argument-dependent NVIC writes


class Ctx(object):
    def __init__(self, summaries=None, func_name=None, absolute=False):
        self.summaries = summaries or {}
        self.func_name = func_name      # function being analysed (for mask_neutral)
        self.absolute = absolute        # absolute pass: nothing may stay symbolic
        self.notes = []                 # (ea, text)

    def note(self, ea, text):
        if (ea, text) not in self.notes:
            self.notes.append((ea, text))


def subst_set(field, sset, st):
    """Replace symbolic entry/arg values of a callee summary using the
    caller's state at the call site."""
    out = set()
    for v in sset:
        if v == ("entry", field):
            out |= set(st.p if field == PRIMASK else st.b)
        elif v[0] == "entry":
            out.add(("unres", "summary refers to entry(%s)" % v[1]))
        elif v[0] == "arg":
            r = int(v[1][1:])
            val = st.regs.get(r)
            if val is None:
                out.add(("unres", "argument %s not known at call" % v[1]))
            else:
                out.update(mask_values(field, val))
        elif v[0] == "x":
            out.update(mask_values(field, subst_expr(v, st.regs, st)))
        else:
            out.add(v)
    return normalize(field, out)


def _val(regs, o):
    """Value of an operand as a core value, or None."""
    if o[0] == "imm":
        return C(o[1])
    if o[0] == "shifted":
        v = _val(regs, ("reg", o[1]))
        return mk_expr(o[2], v, C(o[3]))
    if o[0] == "reg":
        if o[1] == 15:
            return ("unres", "pc operand")
        return regs.get(o[1], ("unres", "r%d not set in this function" % o[1]))
    return None


def _const_members(v):
    """The constants a value can be, or None if any alternative is not a constant."""
    if v[0] == "c":
        return [v[1]]
    if v[0] == "anyof" and all(m[0] == "c" for m in v[1]):
        return [m[1] for m in v[1]]
    return None


def mem_store(mem, addr, size, val):
    """Record a store of val (size bytes) at frame offset addr; overlapping slots die."""
    for k in list(mem):
        if k[0] < addr + size and addr < k[0] + k[1]:
            del mem[k]
    if size == 4:
        mem[(addr, 4)] = val
        return
    mask = 0xFF if size == 1 else 0xFFFF
    cm = _const_members(val)
    if cm is None and val[0] in ("arg", "x"):
        mem[(addr, size)] = mk_expr("uxtb" if size == 1 else "uxth", val)
    elif cm is None:
        mem[(addr, size)] = ("unres", "sub-word store of a non-constant")
    else:
        vals = set(c & mask for c in cm)
        mem[(addr, size)] = C(next(iter(vals))) if len(vals) == 1 else \
            ("anyof", frozenset(C(x) for x in vals))


def mem_load(mem, addr, size, signed):
    v = mem.get((addr, size))
    if v is None:
        return ("unres", "loaded from memory")
    if size == 4 or not signed:
        return v
    cm = _const_members(v)
    if cm is None and v[0] in ("arg", "x"):
        return mk_expr("sxtb" if size == 1 else "sxth", v)
    if cm is None:
        return ("unres", "sign extension of a non-constant")
    sign = 0x80 if size == 1 else 0x8000
    ext = 0xFFFFFF00 if size == 1 else 0xFFFF0000
    vals = set((c | ext) if c & sign else c for c in cm)
    return C(next(iter(vals))) if len(vals) == 1 else ("anyof", frozenset(C(x) for x in vals))


def store_target(regs, m):
    """Where does a store through memory operand m go? Returns
    ('stack', frame_offset) | ('addrs', [addresses]) | ('near', base) | ('unknown', None)."""
    if m[0] == "mem":
        bv = regs.get(m[1])
        off = m[2]
        if bv is None:
            return ("unknown", None)
        if bv[0] == "sp":
            return ("stack", bv[1] + off)
        cm = _const_members(bv)
        if cm is not None:
            return ("addrs", [(c + off) & 0xFFFFFFFF for c in cm])
        if has_arg(bv):
            return ("sym", mk_expr("add", bv, C(off)) if off else bv)
        if bv[0] == "near":
            return ("near", bv[1])
        return ("unknown", None)
    if m[0] == "memx":                           # [base, index, lsl #shift]
        bv, iv = regs.get(m[1]), regs.get(m[2])
        if bv is None or iv is None:
            return ("unknown", None)
        bm, im = _const_members(bv), _const_members(iv)
        if bv[0] == "sp" and im is not None and len(im) == 1:
            return ("stack", bv[1] + _s32(im[0] << m[3]))
        if (has_arg(bv) or has_arg(iv)) and bv[0] != "sp" and iv[0] != "sp":
            addr = mk_expr("add", bv, mk_expr("lsl", iv, C(m[3])))
            if has_arg(addr):
                return ("sym", addr)
        if bm is not None and im is not None and len(bm) * len(im) <= 4 * CONFIG["max_set"]:
            return ("addrs", sorted(set((b + (i << m[3])) & 0xFFFFFFFF for b in bm for i in im)))
        if bm is not None and any(SCS_LO <= b <= SCS_HI for b in bm) and iv[0] != "sp":
            return ("near", next(b for b in bm if SCS_LO <= b <= SCS_HI))
        if bv[0] == "near" and iv[0] != "sp":
            return ("near", bv[1])
    return ("unknown", None)


def _s32(n):
    n &= 0xFFFFFFFF
    return n - (1 << 32) if n >= 0x80000000 else n


def _binbase(mn):
    base = mn
    if base.endswith("s") and base[:-1] in ("add", "sub", "orr", "and", "eor", "lsl", "lsr", "asr", "bic"):
        base = base[:-1]
    return {"addw": "add", "subw": "sub"}.get(base, base)


def _binop(mn, a, b):
    base = _binbase(mn)
    if base == "add":
        return (a + b) & 0xFFFFFFFF
    if base == "sub":
        return (a - b) & 0xFFFFFFFF
    if base == "orr":
        return a | b
    if base == "and":
        return a & b
    if base == "eor":
        return a ^ b
    if base == "bic":
        return a & ~b & 0xFFFFFFFF
    if base == "lsl":
        return (a << b) & 0xFFFFFFFF if b < 32 else 0
    if base == "lsr":
        return a >> b if b < 32 else 0
    if base == "asr":
        return (_s32(a) >> min(b, 31)) & 0xFFFFFFFF
    return None


# ----------------------------------------------------------------------------
# Expression values: ('x', op, a, b) with b None for unary ops. Leaves are
# ('c', n), ('arg', rN), and ('entry', mask). Expressions retain unresolved
# entry dependencies until summary substitution. They let a function summary
# say "writes 1 << (arg(r0) & 31) to ISER0" instead of "some IRQ changed".
# ----------------------------------------------------------------------------
EXPR_UNARY = ("uxtb", "sxtb", "uxth", "sxth")


def has_arg(v):
    return v[0] in ("arg", "x")


def _const_part(v):
    """The constant part K of an address expression of the form K + f(args),
    following add, sub of a constant, and left shifts (GCC folds a register
    base into the shifted form ((n >> 5) + (ISER0 >> 2)) << 2). Everything else
    that depends on an argument contributes 0."""
    k = v[0]
    if k == "c":
        return v[1]
    if k == "x":
        op, a, b = v[1], v[2], v[3]
        if op == "add":
            return (_const_part(a) + _const_part(b)) & 0xFFFFFFFF
        if op == "sub":
            return (_const_part(a) - (b[1] if b[0] == "c" else 0)) & 0xFFFFFFFF
        if op == "lsl" and b[0] == "c" and b[1] < 32:
            return (_const_part(a) << b[1]) & 0xFFFFFFFF
    return 0


def scs_base(v):
    """If expression v is an address that can point into the system control
    space (where the NVIC registers live), the constant part of it; else None."""
    base = _const_part(v)
    return base if SCS_LO <= base <= SCS_HI else None


def _expr_const(op, a, b=None):
    if op == "basepri_max":
        return b if b and (not a or b < a) else a
    if op in EXPR_UNARY:
        bits = 8 if op[-1] == "b" else 16
        x = a & ((1 << bits) - 1)
        if op[0] == "s" and x & (1 << (bits - 1)):
            x -= 1 << bits
        return x & 0xFFFFFFFF
    return _binop(op, a, b)


def _expr_nodes(v):
    if v is None:
        return 0
    if v[0] != "x":
        return 1
    return 1 + _expr_nodes(v[2]) + _expr_nodes(v[3])


def mk_expr(op, a, b=None):
    """Fold constants; retain expressions over arguments and entry masks."""
    if op == "basepri_max":
        if b == C(0) or a == b:
            return a
        if a == C(0):
            return b
    opnds = [a] if b is None else [a, b]
    for v in opnds:
        if v[0] == "unres":
            return v
    ms = [_const_members(v) for v in opnds]
    if all(m is not None for m in ms):
        if len(opnds) == 1:
            res = set(_expr_const(op, x) for x in ms[0])
        else:
            if op != "basepri_max" and len(ms[0]) * len(ms[1]) > 4 * CONFIG["max_set"]:
                return ("unres", "arithmetic")
            res = set(_expr_const(op, x, y) for x in ms[0] for y in ms[1])
        if len(res) > (max(CONFIG["max_set"], 1 << CONFIG["prio_bits"]) if op == "basepri_max" else CONFIG["max_set"]):
            return ("unres", "arithmetic")
        return C(next(iter(res))) if len(res) == 1 else ("anyof", frozenset(C(r) for r in res))
    # Reading an entry mask already yields only its implemented bits.
    # This identity is needed when an MSR helper receives a saved entry mask.
    if op == "and" and a[0] == "entry" and b[0] == "c" and a[1] in (PRIMASK, BASEPRI):
        valid = 1 if a[1] == PRIMASK else basepri_mask()
        if (b[1] & valid) == valid:
            return a
    if op == "and" and a[0] == "x" and a[1] == "basepri_max" and b[0] == "c" and (b[1] & basepri_mask()) == basepri_mask():
        return a
    for v in opnds:
        if v[0] not in ("c", "arg", "x") and v not in (("entry", PRIMASK), ("entry", BASEPRI)):
            return ("unres", "arithmetic on non-constant")
    # same-width extensions only depend on the low bits: collapse them
    if op in ("uxtb", "sxtb") and a[0] == "x" and a[1] in ("uxtb", "sxtb"):
        return ("x", op, a[2], None)
    if op in ("uxth", "sxth") and a[0] == "x" and a[1] in ("uxth", "sxth"):
        return ("x", op, a[2], None)
    if op == "uxtb" and a[0] == "x" and a[1] == "and" and a[3][0] == "c" and a[3][1] <= 0xFF:
        return a
    if op == "and" and b[0] == "c" and b[1] <= 0xFF and a[0] == "x" and a[1] == "uxtb":
        return mk_expr("and", a[2], b)
    if op == "and" and b[0] == "c" and a[0] == "x" and a[1] == "and" and a[3][0] == "c":
        return mk_expr("and", a[2], C(a[3][1] & b[1]))
    if op == "add" and b[0] == "c" and b[1] == 0:
        return a
    expr = ("x", op, a, b)
    if _expr_nodes(expr) > CONFIG["max_expr_nodes"]:
        return VALUE_TOP
    return expr


def subst_expr(v, regs, st=None):
    """Substitute callee arguments and entry masks once, in caller context."""
    k = v[0]
    if k == "arg":
        return regs.get(int(v[1][1:]), ("unres", "argument %s not known at call" % v[1]))
    if k == "entry" and st is not None and v[1] in (PRIMASK, BASEPRI):
        return read_mask(st.p if v[1] == PRIMASK else st.b)
    if k == "x":
        a = subst_expr(v[2], regs, st)
        b = subst_expr(v[3], regs, st) if v[3] is not None else None
        return mk_expr(v[1], a, b)
    return v


_SYM = {"add": "+", "sub": "-", "and": "&", "orr": "|", "eor": "^", "bic": "&~",
        "lsl": "<<", "lsr": ">>"}


def fmt_expr(v):
    k = v[0]
    if k == "c":
        return "0x%X" % v[1]
    if k == "arg":
        return "arg(%s)" % v[1]
    if k == "entry":
        return "entry(%s)" % v[1]
    if k == "x":
        if v[1] == "basepri_max":
            return "basepri_max(%s, %s)" % (fmt_expr(v[2]), fmt_expr(v[3]))
        if v[3] is None:
            return "%s(%s)" % (v[1], fmt_expr(v[2]))
        return "(%s %s %s)" % (fmt_expr(v[2]), _SYM.get(v[1], v[1]), fmt_expr(v[3]))
    return "?"


def apply_effect(nv, fx, ea, addr, val, size, definite, ctx, regs=None, st=None):
    """One argument-dependent NVIC write: store val (size bytes) to address
    addr. regs: the caller's registers at a call site, to substitute for the
    arguments (None: addr and val are already in terms of this function's own
    state). Returns (nv, fx). Concrete after substitution: applied to nv now (a
    write that happens on only some paths joins with the old state, so IRQs it
    touches become 'possibly'). Still depending on arguments: kept in fx for
    the caller's own summary; in an absolute pass nothing may stay symbolic,
    so every IRQ the register covers is marked possibly changed."""
    a = subst_expr(addr, regs, st) if regs is not None else addr
    v = subst_expr(val, regs, st) if regs is not None else val
    am = _const_members(a)
    if am is not None and all(not (SCS_LO <= c <= SCS_HI) for c in am):
        return nv, fx
    if am is not None and has_arg(v) and not ctx.absolute:
        am = None                # address known, value still depends on an argument: keep symbolic
    if am is not None:
        outs = [nvic_store(nv, c, v, size, ctx, ea, quiet=not definite)
                if SCS_LO <= c <= SCS_HI else nv for c in am]
        new = outs[0]
        for o in outs[1:]:
            new = join_nv(new, o)
        if not definite:
            new = join_nv(nv, new)
        return new, fx
    if (has_arg(a) or (_const_members(a) is not None and has_arg(v))) and not ctx.absolute:
        fx = dict(fx)
        key = (ea, a, v, size)
        fx[key] = bool(definite and fx.get(key, True))
        return nv, fx
    # A symbolic base is a heuristic, not a proof of the final address.
    return unknown_store(nv, fx, ctx, ea)


def unknown_store(nv, fx, ctx, ea):
    """Conservative fallback for an unbounded destination in the tracked NVIC.

    Earlier deferred effects must not overwrite the unknown result definitely
    when replayed by a summary. Full effect ordering remains a separate issue.
    """
    if _P23_STACK is not None and getattr(ctx, "_p23_local_site", None) == ea:
        _P23_STACK.record(ctx, ea)
        ctx.note(ea, "stack provenance: valid local SRAM write; exact address unresolved; NVIC preserved (ABI assumption)")
        return nv, fx
    ctx.note(ea, "unresolved store destination: NVIC enable/priority may change")
    return (nv_unknown(nv, "unknown store address"),
            dict((key, False) for key in fx))


def subst_reg(v, st):
    """Turn a callee's return value (relative to its entry) into a value in the
    caller, using the caller's state at the call site."""
    k = v[0]
    if k == "c":
        return v
    if k == "entry":
        s = st.p if v[1] == PRIMASK else st.b
        return read_mask(s)
    if k == "anyof":
        return value_from_members(set().union(*(_members(subst_reg(m, st)) for m in v[1])),
                                  max(CONFIG["max_set"], 1 << CONFIG["prio_bits"]))
    if k == "arg":
        r = int(v[1][1:])
        return st.regs.get(r, ("unres", "argument %s not known at call" % v[1]))
    if k == "x":
        return subst_expr(v, st.regs, st)
    return ("unres", "return value: %s" % (v[1] if k == "unres" else k))


def _address_add(value, offset):
    if value[0] == "sp":
        return ("sp", value[1] + offset)
    return mk_expr("add", value, C(offset))


def _scalar(ins, mn, ops, st, ctx):
    # Internal transfer only: no synthetic CFG nodes or extra instruction addresses.
    return step_unconditional(Insn(ins.ea, mn, ops, ins.size, ins.text), st, ctx)


def _memory_group(ins, st, ctx):
    """Supported scalar writeback, doubleword, and register-list transfers.
    All addresses are based on the original base; writeback occurs at the end.
    Assumes successful, architecturally valid aligned accesses.
    """
    mn, ops = ins.mn, ins.ops
    load = mn.startswith("ld")
    scalar = mn in ("ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "str", "strb", "strh")
    if scalar:
        if len(ops) < 2 or ops[1][0] != "memwb":
            return None
        m = ops[1]; base, off, mode = m[1:]
        out = _scalar(ins, mn, [ops[0], ("mem", base, off if mode == "pre" else 0) if mode in ("pre", "post") else ("other", "mem")], st, ctx)
        out.regs[base] = _address_add(st.regs.get(base, VALUE_TOP), off) if mode in ("pre", "post") and not (load and ops[0] == ("reg", base)) else VALUE_TOP
        return out
    if mn in ("ldrex", "ldrexb", "ldrexh"):
        return _scalar(ins, {"ldrex":"ldr", "ldrexb":"ldrb", "ldrexh":"ldrh"}[mn], ops, st, ctx)
    if mn in ("strex", "strexb", "strexh"):
        # Approved success-only assumption, not conservative for failed STREX.
        ctx.note(ins.ea, "ASSUMPTION: exclusive store succeeds; failure not modelled")
        if len(ops) == 3 and ops[0][0] == "reg":
            out = _scalar(ins, {"strex":"str", "strexb":"strb", "strexh":"strh"}[mn], ops[1:], st, ctx)
            out.regs[ops[0][1]] = C(0)
            return out
        regs = dict(st.regs)
        if ops and ops[0][0] == "reg": regs[ops[0][1]] = VALUE_TOP
        nv, fx = unknown_store(st.nv, st.fx, ctx, ins.ea)
        return State(st.p, st.b, regs, {}, nv, fx)
    elif mn in ("ldrd", "strd", "ldm", "ldmia", "ldmfd", "ldmdb", "stm", "stmia", "stmdb", "stmfd"):
        base = None; wb = False; offset = 0; delta = 0; lst = []
        if mn in ("ldrd", "strd") and len(ops) == 3 and all(o[0] == "reg" for o in ops[:2]):
            lst = [o[1] for o in ops[:2]]
            m = ops[2]
            if m[0] in ("mem", "memwb"):
                base, offset = m[1:3]
                if m[0] == "memwb":
                    wb = True; delta = offset
                    if m[3] == "post": offset = 0
                    elif m[3] != "pre": base = None
        elif len(ops) == 2 and ops[0][0] in ("reg", "regwb") and ops[1][0] == "reglist":
            base = ops[0][1]; wb = ops[0][0] == "regwb"
            lst = sorted(ops[1][1]); delta = 4 * len(lst)
            if mn in ("stmdb", "stmfd", "ldmdb"):
                delta = -delta; offset = delta
        if base is not None and lst and not (wb and base in lst):
            # Load into a separate result so loading the base does not change later addresses.
            out = State(st.p, st.b, dict(st.regs), dict(st.mem), dict(st.nv), dict(st.fx))
            if load:
                for i,r in enumerate(lst):
                    if r != 15:
                        one = _scalar(ins, "ldr", [("reg",r), ("mem",base,offset+4*i)], st, ctx)
                        out.regs[r] = one.regs[r]
            else:
                for i,r in enumerate(lst):
                    out = _scalar(ins, "str", [("reg",r), ("mem",base,offset+4*i)], out, ctx)
            if wb: out.regs[base] = _address_add(st.regs.get(base, VALUE_TOP), delta)
            return out
        # Unsupported group: never retain stale outputs/writeback or memory effects.
        regs = dict(st.regs); mem = dict(st.mem); nv, fx = st.nv, st.fx
        for o in ops:
            if o[0] in ("reg", "regwb", "memwb"):
                regs[o[1]] = VALUE_TOP
            elif load and o[0] == "reglist":
                for r in o[1]: regs[r] = VALUE_TOP
        if not load:
            mem = {}; nv, fx = unknown_store(nv, fx, ctx, ins.ea)
        return State(st.p, st.b, regs, mem, nv, fx)
    return None


def _base_step_unconditional(ins, st, ctx):
    """Transfer for the executed outcome, independent of predication."""
    mn, ops = ins.mn, ins.ops
    if mn in _UNPRIVILEGED:
        ctx.note(ins.ea, 'ASSUMPTION: unprivileged memory access succeeds')
        normalized = copy.copy(ins); normalized.mn = _UNPRIVILEGED[mn]
        return _step_unconditional(normalized, st, ctx)
    p, b = st.p, st.b
    regs = dict(st.regs)
    mem = dict(st.mem)
    nv = st.nv
    fx = st.fx

    def unres(reason):
        return ("unres", reason)

    # ---- calls ------------------------------------------------------------
    if ins.is_call:
        callee = ins.callee
        why = "clobbered by call to %s" % (callee or "indirect target")
        summ = ctx.summaries.get(callee) if callee else None
        if isinstance(summ, str):            # "noreturn": analyze() stops the flow here
            return State(p, b, regs, mem, nv, fx)
        if any(regs.get(r, ("",))[0] == "sp" for r in range(4)):
            mem = {}      # a pointer into our frame was handed over: forget slots
        if callee is None and ctx.func_name in CONFIG["mask_neutral"]:
            ctx.note(ins.ea, "ASSUMPTION: indirect call inside %s (config mask_neutral) "
                             "assumed to leave PRIMASK/BASEPRI unchanged" % ctx.func_name)
            summ = None
        elif callee is None:
            p = b = frozenset([unres("indirect call")])
            ctx.note(ins.ea, "indirect call: masks afterwards unresolved")
            summ = None
            nv = nv_unknown(nv, "indirect call")
        elif callee in CONFIG["mask_neutral"]:
            ctx.note(ins.ea, "ASSUMPTION: call to %s assumed to leave PRIMASK/BASEPRI "
                             "unchanged (config mask_neutral)" % callee)
            summ = None
        elif summ is not None:
            if summ.incomplete:
                ctx.note(ins.ea, "call to %s has incomplete control-flow summary; known returns only" % callee)
            p = subst_set(PRIMASK, summ.p, st)
            b = subst_set(BASEPRI, summ.b, st)
            nv = subst_nv(summ.nv, st.nv)
            # A callee with a globally uncertain NVIC effect may have overwritten
            # earlier deferred caller effects. Keep those effects optional.
            if any(v[0] == "unres" for v in summ.nv["rest"][1]):
                fx = dict((key, False) for key in fx)
            for (_kea, addr, val, size), definite in sorted(summ.fx.items(), key=repr):
                nv, fx = apply_effect(nv, fx, ins.ea, addr, val, size,
                                      definite, ctx, st.regs, st)
        else:
            p = b = frozenset([("after", callee)])
            nv = nv_unknown(nv, "call to %s has no summary" % callee)
            ctx.note(ins.ea, "call to %s has no summary (recursion or outside the "
                             "analysed functions): masks stay after_call(%s)" % (callee, callee))
        for r in CALL_CLOBBERED:
            regs[r] = unres(why)
        if summ is not None:
            for r in summ.kept:                # callee provably leaves rN as it found it
                if st.regs.get(r) is not None:
                    regs[r] = st.regs[r]
        if summ is not None and summ.r0 is not None:
            regs[0] = subst_reg(summ.r0, st)
        return State(p, b, regs, mem, nv, fx)

    grouped = _memory_group(ins, st, ctx)
    if grouped is not None:
        return grouped

    # ---- mask instructions ---------------------------------------------------
    if mn in ("cpsid", "cpsie"):
        flags = ops[0][1] if ops and ops[0][0] == "cpsflags" else ""
        val = 1 if mn == "cpsid" else 0
        if "i" in flags:
            p = frozenset([C(val)])
        if "f" in flags:
            ctx.note(ins.ea, "FAULTMASK used (%s f), not modelled" % mn)
        if not flags:
            p = frozenset([unres("cps flags not recognised")])
            ctx.note(ins.ea, "%s with unrecognised flags" % mn)
    elif mn == "msr":
        sp = [o[1] for o in ops if o[0] == "special"]
        src = [o[1] for o in ops if o[0] == "reg"]
        name = sp[0] if sp else "?"
        if name in (PRIMASK, BASEPRI, "BASEPRI_MAX"):
            v = _val(regs, ("reg", src[0])) if src else unres("msr source is not a register")
            field = PRIMASK if name == PRIMASK else BASEPRI
            mvals = mask_values(field, v)
            for mv in mvals:
                if mv[0] == "unres":
                    ctx.note(ins.ea, "%s written with unresolved value (%s)" % (name, mv[1]))
            if name == PRIMASK:
                p = normalize(PRIMASK, mvals)
            elif name == BASEPRI:
                b = normalize(BASEPRI, mvals)
            else:
                out = set()
                for mv in mvals:
                    out |= set(apply_basepri_max(b, mv))
                b = normalize(BASEPRI, out)
        elif name == "FAULTMASK":
            ctx.note(ins.ea, "FAULTMASK used (msr), not modelled")
    elif mn == "mrs":
        dst = [o[1] for o in ops if o[0] == "reg"]
        sp = [o[1] for o in ops if o[0] == "special"]
        name = sp[0] if sp else "?"
        if dst:
            d = dst[0]
            if name in (PRIMASK, BASEPRI):
                s = p if name == PRIMASK else b
                regs[d] = read_mask(s)
            else:
                regs[d] = unres("mrs %s" % name)
    # ---- register and stack-slot tracking --------------------------------------
    elif mn in ("mov", "movs", "movw") and len(ops) >= 2 and ops[0][0] == "reg":
        v = _val(regs, ops[1])
        regs[ops[0][1]] = v if v is not None else unres("mov from non-register")
    elif mn == "mvn" and len(ops) >= 2 and ops[0][0] == "reg":
        v = _val(regs, ops[1])
        regs[ops[0][1]] = C(~v[1]) if v is not None and v[0] == "c" else unres("mvn of non-constant")
    elif mn == "movt" and len(ops) >= 2 and ops[0][0] == "reg" and ops[1][0] == "imm":
        old = regs.get(ops[0][1])
        regs[ops[0][1]] = (C(((ops[1][1] & 0xFFFF) << 16) | (old[1] & 0xFFFF))
                           if old is not None and old[0] == "c" else unres("movt on non-constant"))
    elif mn in ("ldr", "ldrb", "ldrh", "ldrsb", "ldrsh") and ops and ops[0][0] == "reg":
        val = unres("loaded from memory")
        if mn == "ldr" and len(ops) >= 2 and ops[1][0] == "lit":
            val = C(ops[1][1])
        elif len(ops) >= 2 and ops[1][0] in ("mem", "memx"):
            kind, address = store_target(regs, ops[1])
            size = {"ldr": 4, "ldrb": 1, "ldrsb": 1, "ldrh": 2, "ldrsh": 2}[mn]
            signed = mn in ("ldrsb", "ldrsh")
            if kind == "stack":
                val = mem_load(mem, address, size, signed)
            elif kind == "addrs" and address and not fx:
                # Deferred writes may have changed NVIC fields; until Phase 6
                # resolves ordering, never infer a read from their stale values.
                values = set()
                for a in address:
                    cm = _const_members(nvic_load(nv, a, size, signed))
                    if cm is None:
                        break
                    values.update(cm)
                    if len(values) > CONFIG["max_set"]:
                        break
                else:
                    val = value_from_members(C(c) for c in values)
        regs[ops[0][1]] = val
    elif mn in ("str", "strb", "strh") and len(ops) >= 2 and ops[0][0] == "reg":
        size = 4 if mn == "str" else (1 if mn == "strb" else 2)
        val = _val(regs, ops[0])
        kind, tgt = store_target(regs, ops[1])
        if kind == "stack":
            mem_store(mem, tgt, size, val)
        elif kind == "addrs" and has_arg(val) and not ctx.absolute and \
                any(SCS_LO <= eff <= SCS_HI for eff in tgt):
            # constant NVIC address, value depends on an argument: keep it symbolic
            for eff in tgt:
                if SCS_LO <= eff <= SCS_HI:
                    nv, fx = apply_effect(nv, fx, ins.ea, C(eff), val, size,
                                          len(tgt) == 1, ctx)
        elif kind == "addrs":                      # one of several constant addresses
            outs = [nvic_store(nv, eff, val, size, ctx, ins.ea)
                    if SCS_LO <= eff <= SCS_HI else nv for eff in tgt]
            nv = outs[0]
            for o in outs[1:]:
                nv = join_nv(nv, o)
        elif kind == "sym":                        # address depends on an argument
            mem = {}  # may alias the stack
            nv, fx = apply_effect(nv, fx, ins.ea, tgt, val, size, True, ctx)
        else:                                      # unknown or unbounded near address
            mem = {}
            nv, fx = unknown_store(nv, fx, ctx, ins.ea)
    elif mn.startswith(('str','stm','strex','vstr','vstm','vpush')):
        mem = {}
        nv, fx = unknown_store(nv, fx, ctx, ins.ea)
        for o in ops:
            if o[0] in ('memwb','regwb'):
                regs[o[1]] = VALUE_TOP
        if mn.startswith('strex') and ops and ops[0][0] == 'reg':
            regs[ops[0][1]] = VALUE_TOP
        ctx.note(ins.ea, 'unresolved store: unsupported instruction %s' % mn)
    elif mn in BINOPS and ops and ops[0][0] == "reg":
        d = ops[0][1]
        if len(ops) == 3:
            va, vb = _val(regs, ops[1]), _val(regs, ops[2])
        elif len(ops) == 2:
            va, vb = _val(regs, ops[0]), _val(regs, ops[1])
        else:
            va = vb = None
        base = _binbase(mn)
        # Register-controlled shift amounts use the low byte, not all 32 bits.
        if vb is not None and base in ("lsl", "lsr", "asr") and ops[-1][0] == "reg":
            vb = mk_expr("uxtb", vb)
        if va is None or vb is None:
            regs[d] = unres("arithmetic")
        elif _const_members(va) is not None and _const_members(vb) is not None:
            ca, cb = _const_members(va), _const_members(vb)
            res_set = set()
            if len(ca) * len(cb) <= 4 * CONFIG["max_set"]:
                for x in ca:
                    for y in cb:
                        r = _binop(mn, x, y)
                        if r is None:
                            res_set = None
                            break
                        res_set.add(r)
                    if res_set is None:
                        break
            else:
                res_set = None
            if res_set is None or len(res_set) > CONFIG["max_set"]:
                regs[d] = unres("arithmetic")
            elif len(res_set) == 1:
                regs[d] = C(next(iter(res_set)))
            else:
                regs[d] = ("anyof", frozenset(C(r) for r in res_set))
        elif (has_arg(va) or has_arg(vb)) and mk_expr(base, va, vb)[0] != "unres":
            regs[d] = mk_expr(base, va, vb)      # arithmetic on arguments stays symbolic
        elif va[0] == "sp" and vb[0] == "c" and base in ("add", "sub"):
            regs[d] = ("sp", va[1] + (_s32(vb[1]) if base == "add" else -_s32(vb[1])))
        elif va[0] == "c" and vb[0] == "sp" and base == "add":
            regs[d] = ("sp", vb[1] + _s32(va[1]))
        elif base == "add" and va[0] == "c" and SCS_LO <= va[1] <= SCS_HI and vb[0] != "sp":
            regs[d] = ("near", va[1])             # known SCS register + unknown offset
        elif base == "add" and vb[0] == "c" and SCS_LO <= vb[1] <= SCS_HI and va[0] != "sp":
            regs[d] = ("near", vb[1])
        elif base == "add" and va[0] == "near" and vb[0] == "c":
            regs[d] = ("near", (va[1] + vb[1]) & 0xFFFFFFFF)
        elif base == "add" and va[0] == "near" and vb[0] != "sp":
            regs[d] = ("near", va[1])
        elif base == "add" and vb[0] == "near" and va[0] != "sp":
            regs[d] = ("near", vb[1])
        else:
            regs[d] = unres("arithmetic on non-constant")
    elif mn == "push":
        lst = next((o[1] for o in ops if o[0] == "reglist"), None)
        sp = regs.get(13)
        if lst is not None and sp is not None and sp[0] == "sp":
            newk = sp[1] - 4 * len(lst)
            for i, r in enumerate(sorted(lst)):
                mem_store(mem, newk + 4 * i, 4, _val(regs, ("reg", r)))
            regs[13] = ("sp", newk)
        else:
            regs[13] = unres("sp not tracked")
            mem = {}
    elif mn == "pop":
        lst = next((o[1] for o in ops if o[0] == "reglist"), None) or []
        sp = regs.get(13)
        if sp is not None and sp[0] == "sp":
            for i, r in enumerate(sorted(lst)):
                if r != 15:
                    regs[r] = mem.get((sp[1] + 4 * i, 4), unres("popped from stack"))
            regs[13] = ("sp", sp[1] + 4 * len(lst))
        else:
            for r in lst:
                if r != 15:
                    regs[r] = unres("popped from stack")
            regs[13] = unres("sp not tracked")
            mem = {}
    elif mn in EXPR_UNARY and len(ops) == 2 and ops[0][0] == "reg" and ops[1][0] == "reg":
        v = _val(regs, ops[1])
        regs[ops[0][1]] = mk_expr(mn, v) if v is not None else unres("extend of non-register")
    elif mn in ("ldrd", "umull", "smull", "umlal", "smlal"):
        for o in ops[:2]:
            if o[0] == "reg":
                regs[o[1]] = unres("written by %s" % mn)
    elif mn in ("ldm", "ldmia", "ldmfd"):
        for o in ops:
            if o[0] == "reglist":
                for r in o[1]:
                    regs[r] = unres("loaded by %s" % mn)
    elif mn in NO_WRITE or mn in ITSET:
        pass
    elif ops and ops[0][0] == "reg":
        regs[ops[0][1]] = unres("written by %s" % mn)

    return State(p, b, regs, mem, nv, fx)


def _step_unconditional(ins, st, ctx):
    if _D6_INSTRUCTIONS:
        import value_and_sparse_memory as d6
        out = d6.arithmetic(ins, st)
        if out is not None:
            return out
    if _D6_MEMORY is not None:
        return _D6_MEMORY.transfer(ins, st, ctx, _base_step_unconditional)
    return _base_step_unconditional(ins, st, ctx)

_UNKNOWN_FLAGS = (None,)*4

def _production(ctx):
    return getattr(ctx, 'call_handler', None) is not None

def _flag_values(v):
    return _const_members(v) if v is not None else None

def _nz(n):
    n &= 0xffffffff
    return int(bool(n & 0x80000000)), int(n == 0)

def _arithmetic_flags(a,b,subtract):
    r = (a-b if subtract else a+b) & 0xffffffff
    n,z = _nz(r)
    c = int(a >= b) if subtract else int(a+b > 0xffffffff)
    v = int(bool(((a^b) if subtract else ~(a^b)) & (a^r) & 0x80000000))
    return n,z,c,v

def _consensus(flags):
    return tuple(xs[0] if all(x == xs[0] for x in xs) else None for xs in zip(*flags)) if flags else _UNKNOWN_FLAGS

def _update_flags(ins, st, out):
    mn,ops = ins.mn,ins.ops
    if _D6_INSTRUCTIONS:
        import value_and_sparse_memory as d6
        f = d6.arithmetic_footprint(ins)
        if f is not None:
            # Arithmetic with a known non-flag-writing footprint preserves NZCV.
            # For flagged forms conservatively forget flags.
            return _UNKNOWN_FLAGS if 'flags' in f[2] else st.flags
    # Never trust implicit flag-writing encodings inside IT. Explicit CMP/TST
    # still have modeled flag effects. Other unsupported writes kill all flags.
    if mn in ('cmp','cmn','tst','teq') and len(ops)==2:
        a,b = (_flag_values(_val(st.regs,o)) for o in ops)
        if a is not None and b is not None and len(a)*len(b)<=CONFIG['max_set']*4:
            if mn in ('cmp','cmn'):
                return _consensus([_arithmetic_flags(x,y,mn=='cmp') for x in a for y in b])
            return _consensus([(*_nz(x&y if mn=='tst' else x^y),None,st.flags[3]) for x in a for y in b])
        return _UNKNOWN_FLAGS
    if ins.cond and mn.endswith('s') and mn not in ('mrs','msr'):
        return _UNKNOWN_FLAGS
    if mn in ('adds','subs') and len(ops) in (2,3):
        a,b = (_flag_values(_val(st.regs,o)) for o in ops[-2:])
        if a is not None and b is not None and len(a)*len(b)<=CONFIG['max_set']*4:
            return _consensus([_arithmetic_flags(x,y,mn=='subs') for x in a for y in b])
        return _UNKNOWN_FLAGS
    if mn in ('movs','ands','orrs','eors','bics','lsls','lsrs','asrs') and ops and ops[0][0]=='reg':
        values = _flag_values(out.regs.get(ops[0][1]))
        if values is not None:
            return _consensus([(*_nz(x),None,st.flags[3]) for x in values])
        return _UNKNOWN_FLAGS
    # Explicit non-flag-writing subset. Unknown instructions, MSR to APSR,
    # calls and exceptions invalidate flags, rather than reuse stale flags.
    if mn == 'msr' and not any(o[0]=='special' and o[1] in ('PRIMASK','BASEPRI','BASEPRI_MAX','FAULTMASK','CONTROL','MSP','PSP') for o in ops):
        return _UNKNOWN_FLAGS
    if mn in {'mov','movw','movt','mvn','add','addw','sub','subw','orr','and','eor','bic','lsl','lsr','asr','mrs','msr','nop','cpsid','cpsie','dmb','dsb','isb','push','pop','bx','b','cbz','cbnz','wfi','wfe','sev','uxtb','uxth','sxtb','sxth','tbb','tbh'} or mn in ITSET or (mn.startswith('b') and mn[1:] in CONDS) or mn in _UNPRIVILEGED or mn in {'ldr','ldrb','ldrh','ldrsb','ldrsh','str','strb','strh','ldrd','strd','ldm','ldmia','ldmfd','ldmdb','stm','stmia','stmfd','stmdb','ldrex','ldrexb','ldrexh','strex','strexb','strexh'}:
        return st.flags
    return _UNKNOWN_FLAGS

def step_unconditional(ins, st, ctx):
    if _P23_STACK is not None:
        prev = getattr(ctx, "_p23_local_site", None)
        ctx._p23_local_site = ins.ea if _P23_STACK.allows(ins, st, ctx) else None
        try:
            out = _step_unconditional(ins, st, ctx)
        finally:
            ctx._p23_local_site = prev
    else:
        out = _step_unconditional(ins, st, ctx)
    if _production(ctx):
        out.flags = _update_flags(ins, st, out)
    return out

def _condition_code(ins):
    if ins.mn.startswith('b') and ins.mn[1:] in CONDS:
        return ins.mn[1:]
    if ins.cond:
        if ins.pred_code is not None: return ins.pred_code
        # IDA/objdump expose conditional mnemonic suffix where available.
        # Without a reliable suffix, keep both outcomes.
        raw = ins.text.strip().lower().split()
        if raw:
            token = raw[0].split('.')[0]
            if len(token)>2 and token[-2:] in CONDS and token[:-2] == ins.mn:
                return token[-2:]
    return None

def _truth(ins, st):
    if ins.mn in ('cbz','cbnz'):
        values = _flag_values(_val(st.regs,ins.ops[0])) if ins.ops and ins.ops[0][0]=='reg' else None
        if values is None: return None
        a = {int((x==0)==(ins.mn=='cbz')) for x in values}
        return bool(next(iter(a))) if len(a)==1 else None
    code = _condition_code(ins)
    if code is None: return None if ins.cond else True
    # Enumerate at most 16 combinations; only a unanimous outcome is pruned.
    from itertools import product
    outcomes=set()
    for n,z,c,v in product(*( (0,1) if x is None else (x,) for x in st.flags)):
        outcomes.add({'eq':z,'ne':not z,'cs':c,'hs':c,'cc':not c,'lo':not c,'mi':n,'pl':not n,'vs':v,'vc':not v,'hi':c and not z,'ls':not c or z,'ge':n==v,'lt':n!=v,'gt':not z and n==v,'le':z or n!=v,'al':True}[code])
    return bool(next(iter(outcomes))) if len(outcomes)==1 else None

def _is_branch(ins):
    return ins.mn in ('b','cbz','cbnz','bx','tbb','tbh') or (ins.mn.startswith('b') and ins.mn[1:] in CONDS) or ins.unresolved_exit or (ins.ops and ins.ops[0]==('reg',15) and ins.mn not in NO_WRITE)

def _exception_outcomes(ins, st, ctx):
    mode=CONFIG['exception_effects']
    neutral=ins.mn=='svc' and ins.ops and ins.ops[0][0]=='imm' and ins.ops[0][1] in CONFIG['neutral_svc_immediates']
    preserve=neutral or mode=='ignore'
    ctx.coverage_flags.add('exception_behavior_assumed')
    ctx.incomplete_calls.add(ins.ea)
    effect = 'configured neutral SVC' if neutral else 'effects ignored' if preserve else 'effects unresolved'
    continuation = bool(ins.succs) and (preserve or ins.mn!='udf')
    ctx.note(ins.ea, 'synchronous exception %s: %s; %s' % (ins.mn,effect,
             'continuation assumed' if continuation else 'normal path excluded'))
    if not continuation: return ()
    if preserve:
        if _D6_MEMORY is not None:
            return (State(st.p, st.b, dict(st.regs), {}, st.nv, st.fx, st.flags),)
        return (st,)
    top=frozenset([VALUE_TOP])
    return (State(top,top,{r:VALUE_TOP for r in st.regs},{},nv_unknown(st.nv,'unresolved exception'),{}),)

def instruction_outcomes(ins, st, ctx):
    """Execute or skip an instruction. No condition feasibility solving."""
    executed = step_unconditional(ins, st, ctx)
    return (st, executed) if ins.cond else (executed,)


def step(ins, st, ctx):
    """Joined local transfer; CFG terminators are routed by flow_outcomes."""
    outcomes = instruction_outcomes(ins, st, ctx)
    return join_state(*outcomes) if len(outcomes) == 2 else outcomes[0]


def _legacy_flow_outcomes(ins, st, ctx):
    """Return (continuation alternatives, function-exit alternatives).

    Branches have no tracked state change, so ordinary branch successors
    receive the same alternatives. Conditional returns/tail calls route
    only the skipped state to fallthrough, only the executed state to exit.
    """
    if ins.is_call:
        if getattr(ctx, "call_handler", None) is not None:
            executed = ctx.call_handler(ins, st, ctx)
            skipped = (st,) if ins.cond else ()
            return (skipped, executed) if ins.is_return else (skipped + executed, ())
        summary = ctx.summaries.get(ins.callee)
        if summary == "noreturn":
            ctx.note(ins.ea, "call to %s never returns if executed" % ins.callee)
            return ((st,) if ins.cond else ()), ()
        if summary == "incomplete_no_return":
            ctx.note(ins.ea, "call to %s has no recovered return; continuation not analyzed" % ins.callee)
            return ((st,) if ins.cond else ()), ()
    if ins.is_return:
        return ((st,) if ins.cond else ()), (step_unconditional(ins, st, ctx),)
    if ins.unresolved_exit and not ins.succs:
        return (), ()
    # With recovered local targets, continue only those edges. A conditional
    # skipped edge also receives the unchanged state. Indirect PC transfers
    # have no modeled mask/memory effect; no hypothetical destinations added.
    if ins.unresolved_exit and ins.cond and ins.succs == [ins.ea + ins.size]:
        return (st,), ()
    return instruction_outcomes(ins, st, ctx), ()


def flow_outcomes(ins, st, ctx):
    if not _production(ctx): return _legacy_flow_outcomes(ins,st,ctx)
    t = _truth(ins, st)
    skip = (st,) if t is not True else ()
    if t is False: return skip, ()
    if ins.mn in ('svc','udf','bkpt'):
        return skip + _exception_outcomes(ins,st,ctx), ()
    # Execute the taken outcome exactly once; avoid speculative call effects
    # for a known-false predicate. Preserve the original mnemonic/IT marker
    # for flag handling on ordinary executed instructions.
    if ins.is_call:
        e = ctx.call_handler(ins,st,ctx)
        return (skip,e) if ins.is_return else (skip+e,())
    if ins.is_return: return skip,(step_unconditional(ins,st,ctx),)
    return skip+(step_unconditional(ins,st,ctx),),()


def _branch_routes(ins, packed, ctx):
    # Ordinary branches need edge-specific state routing, not one joined
    # transfer sent to every successor. Only recovered edges can be followed.
    out={}; fall=ins.ea+ins.size
    conditional=ins.cond or ins.mn in ('cbz','cbnz') or (ins.mn.startswith('b') and ins.mn[1:] in CONDS and ins.mn!='bal')
    for st in packed.expand():
        t=_truth(ins,st) if conditional else True
        if t is not False and ins.unresolved_exit:
            ctx.executed_unresolved.add(ins.ea)
        def add(target,value):
            one=CorrelatedState([value],packed.limit)
            out[target]=one if target not in out else out[target].join(one)
        if conditional and fall not in ins.succs and not ins.unresolved_exit and ins.branch_target is None:
            # Synthetic/malformed CFG: edge identities unavailable.
            for target in ins.succs: add(target,st)
            continue
        if t is not False:
            targets=[x for x in ins.succs if not conditional or x!=fall or ins.branch_target==fall]
            if targets:
                executed=step_unconditional(ins,st,ctx)
                for target in targets: add(target,executed)
        if conditional and t is not True and fall in ins.succs: add(fall,st)
    return out

# ============================================================================
# CORE: dataflow over one function
# ============================================================================
# Correlated states are immutable by convention: transfers never mutate the
# input State dictionaries. Only singleton alternatives use ordinary States;
# multiple alternatives share exact entries and retain missing keys in deltas.
# The public plugin remains a single file; no prototype module is imported.
_PACK_MAPS = ("regs", "mem", "nv", "fx")


def _pack_entries(st):
    entries = {(('p', None), st.p), (('b', None), st.b), (('flags', None), st.flags)}
    for name in _PACK_MAPS:
        entries.update(((name, k), v) for k, v in getattr(st, name).items())
    return frozenset(entries)


def _unpack_entries(entries):
    fields = {name: {} for name in _PACK_MAPS}
    scalars = {}
    for (name, k), v in entries:
        if name in fields:
            fields[name][k] = v
        else:
            scalars[name] = v
    return State(scalars['p'], scalars['b'], flags=scalars.get('flags',_UNKNOWN_FLAGS), **fields)


def _stable_key(v):
    if isinstance(v, frozenset):
        return ('set', tuple(sorted((_stable_key(x) for x in v), key=repr)))
    if isinstance(v, tuple):
        return ('tuple', tuple(_stable_key(x) for x in v))
    return (type(v).__name__, v)


def _project_states(states):
    # Stable order makes lossy joins reproducible across hash seeds.
    states = tuple(states)
    if not states:
        return None
    if len(states) == 1:
        return states[0]
    ordered = sorted(states, key=lambda st: repr(_stable_key(st.key())))
    out = ordered[0]
    for st in ordered[1:]:
        out = join_state(out, st)
    return out


class CorrelatedState:
    """Nonempty bounded disjunction. Widening is sticky only at its own point.

    Singletons avoid all flattened common/delta storage. Multiple alternatives
    are condensed at every construction; no parallel independent state map.
    """
    __slots__ = ('single', 'common', 'deltas', 'widened', 'limit')

    def __init__(self, states, limit=None, widened=False):
        self.limit = CONFIG['max_alternatives'] if limit is None else limit
        if type(self.limit) is not int or self.limit < 1:
            raise ValueError('max_alternatives must be a positive integer')
        by_key = {st.key(): st for st in states}
        if not by_key:
            raise ValueError('empty correlated state; omit unreachable point instead')
        unique = tuple(by_key.values())
        self.widened = widened or len(unique) > self.limit
        self.common = self.deltas = None
        if self.widened:
            self.single = _project_states(unique)
        elif len(unique) == 1:
            self.single = unique[0]
        else:
            self.single = None
            snapshots = tuple(_pack_entries(st) for st in unique)
            self.common = frozenset.intersection(*snapshots)
            self.deltas = frozenset(s - self.common for s in snapshots)

    def __len__(self):
        return 1 if self.single is not None else len(self.deltas)

    def expand(self):
        if self.single is not None:
            return (self.single,)
        return tuple(_unpack_entries(self.common | d) for d in self.deltas)

    def project(self):
        return _project_states(self.expand())

    def key(self):
        if self.single is not None:
            return self.widened, self.single.key()
        return self.widened, self.common, self.deltas

    def join(self, incoming):
        if self.limit != incoming.limit:
            raise ValueError('correlation limits differ')
        # Widening must retain the original deterministic projection semantics.
        if self.widened or incoming.widened:
            return CorrelatedState(self.expand() + incoming.expand(), self.limit, True)
        if self.single is not None and incoming.single is not None:
            if self.single.key() == incoming.single.key():
                return self
            return CorrelatedState((self.single, incoming.single), self.limit)

        # For an exact disjunction, common is the intersection of its full
        # alternatives. Intersect the two common sets, then move entries no
        # longer shared into each side's deltas. Set union deduplicates exact
        # alternatives without unpacking States or building State.key tuples.
        left_common = self.common if self.single is None else _pack_entries(self.single)
        right_common = incoming.common if incoming.single is None else _pack_entries(incoming.single)
        left_deltas = self.deltas if self.single is None else (frozenset(),)
        right_deltas = incoming.deltas if incoming.single is None else (frozenset(),)
        if left_common == right_common:
            common = left_common
            deltas = frozenset(left_deltas) | frozenset(right_deltas)
        else:
            common = left_common & right_common
            left_extra = left_common - common
            right_extra = right_common - common
            deltas = frozenset(d | left_extra for d in left_deltas) | frozenset(d | right_extra for d in right_deltas)
        if len(deltas) > self.limit:
            return CorrelatedState(self.expand() + incoming.expand(), self.limit)
        # At least one side was a multiple-alternative exact state, so union
        # cannot be a singleton. Reuse unchanged immutable-by-convention data.
        if self.single is None and common == self.common and deltas == self.deltas:
            return self
        if incoming.single is None and common == incoming.common and deltas == incoming.deltas:
            return incoming
        result = CorrelatedState.__new__(CorrelatedState)
        result.limit, result.widened = self.limit, False
        result.single, result.common, result.deltas = None, common, deltas
        return result

    def outcomes(self, ins, ctx):
        if ins.is_call and getattr(ctx, "call_handler", None) is not None:
            # Bound distinct outcomes incrementally, not the full cross product.
            continuing = exits = None
            for st in sorted(self.expand(), key=lambda x: repr(_stable_key(x.key()))):
                c, e = flow_outcomes(ins, st, ctx)
                for value in c:
                    p = CorrelatedState([value], self.limit)
                    continuing = p if continuing is None else continuing.join(p)
                for value in e:
                    p = CorrelatedState([value], self.limit)
                    exits = p if exits is None else exits.join(p)
            return continuing, exits
        continuing, exits = [], []
        for st in self.expand():
            c, e = flow_outcomes(ins, st, ctx)
            continuing.extend(c)
            exits.extend(e)
        # Do not propagate this point's sticky widening flag to successors.
        # The continuation is already at the destination's input boundary.
        return (CorrelatedState(continuing, self.limit) if continuing else None,
                CorrelatedState(exits, self.limit) if exits else None)


class ProjectedStates(Mapping):
    """Read-only compatibility view for legacy callers/tests, not a second map.

    Production transfer and reporting read packed_states directly. Phase 6
    will replace the existing projected interprocedural boundary.
    """
    def __init__(self, packed):
        self.packed = packed

    def __getitem__(self, ea):
        return self.packed[ea].project()

    def __iter__(self):
        return iter(self.packed)

    def __len__(self):
        return len(self.packed)


_L1_LOOPS = None  # optional offline policy; frozen default

class Result(object):
    pass


def analyze(func, summaries=None, init=None, *, context=None, entry_state=None):
    """Bounded correlated dataflow over recovered CFG. Legacy callers use
    summaries/init; Phase 6A/B can supply a context-specific call handler and
    entry State. Both paths share the same instruction transfer and worklist."""
    ctx = context if context is not None else Ctx(summaries, func.name, absolute=init is not None)
    st0 = initial_state(func.isr if init is None else False)
    if init is not None:
        if len(init) > 2:
            st0.regs.update(init[2])
        st0 = State(init[0], init[1], st0.regs, {},
                    init[3] if len(init) > 3 else nv_rel_default())
    if entry_state is not None:
        st0 = entry_state
    if _production(ctx): ctx.executed_unresolved = set()
    if _D63_LIVENESS is not None and _D6_MEMORY is not None and _production(ctx):
        st0 = _D63_LIVENESS.project(func.name, func.entry, st0)
    states = {func.entry: CorrelatedState([st0])}
    preds = {}
    work = [func.entry]
    pending = {func.entry}
    guard = 0
    loop_obs = {}
    loop_disabled = set()
    loop_policy = _L1_LOOPS if _production(ctx) else None
    loop_headers = loop_policy.loops.get(func.name, {}) if loop_policy else {}
    while work:
        guard += 1
        if guard > 200000:
            raise RuntimeError("dataflow did not converge in %s" % func.name)
        ea = work.pop()
        pending.remove(ea)
        ins = func.insns[ea]
        loop_result = None
        if ea in loop_headers and ea not in loop_disabled:
            loop_result = loop_policy.attempt(func, ea, states[ea], ctx)
            if loop_result is None: loop_disabled.add(ea)
        if loop_result is not None:
            target, out, observations, loop_preds = loop_result
            for point, observation in observations.items():
                loop_obs[point] = loop_obs[point].join(observation) if point in loop_obs else observation
            for point, sources in loop_preds.items(): preds.setdefault(point,set()).update(sources)
            routes = {target:out}
        elif _production(ctx) and not ins.is_call and not ins.is_return and _is_branch(ins) and ins.mn not in ('svc','udf','bkpt'):
            routes = _branch_routes(ins, states[ea], ctx)
        else:
            out, _ = states[ea].outcomes(ins, ctx)
            routes = {target: out for target in ins.succs} if out is not None else {}
        for target,out in routes.items():
            if target not in func.insns:
                continue
            if _D63_LIVENESS is not None and _D6_MEMORY is not None and _production(ctx):
                out = _D63_LIVENESS.packed(func.name, target, out)
            if loop_result is None: preds.setdefault(target, set()).add(ea)
            joined = states[target].join(out) if target in states else out
            if target not in states or joined.key() != states[target].key():
                states[target] = joined
                if target not in pending:
                    work.append(target)
                    pending.add(target)
    # Reporting-only observations must never flow back into loop transfer.
    for point, observation in loop_obs.items():
        states[point] = states[point].join(observation) if point in states else observation
    # Condense recovered exit alternatives separately from continuation paths.
    packed_exit = None
    for ea in func.order:
        ins = func.insns[ea]
        if ea in states and ins.flow_note and (not _production(ctx) or not ins.unresolved_exit or ea in ctx.executed_unresolved):
            ctx.note(ea, ins.flow_note)
        if ea in states and ins.is_return:
            _, exits = states[ea].outcomes(ins, ctx)
            if exits is not None:
                if _D63_LIVENESS is not None and _D6_MEMORY is not None and _production(ctx) and hasattr(_D63_LIVENESS, "exit_packed"):
                    exits = _D63_LIVENESS.exit_packed(func.name, exits)
                packed_exit = exits if packed_exit is None else packed_exit.join(exits)
    # Existing summary interface is an intentionally lossy Phase 6 boundary.
    exit_state = packed_exit.project() if packed_exit is not None else None
    # Report only recovered return paths. Incompleteness is metadata, never
    # an abstract state, artificial return value, or extra worklist path.
    unresolved = ([ea for ea in states if ea in ctx.executed_unresolved]
                  if _production(ctx) else [ea for ea in states if func.insns[ea].unresolved_exit])
    incomplete_calls = []
    for ea in states:
        ins = func.insns[ea]
        if not ins.is_call:
            continue
        summary = ctx.summaries.get(ins.callee)
        if summary == "incomplete_no_return" or (isinstance(summary, Summary) and summary.incomplete):
            incomplete_calls.append(ea)
            ctx.note(ea, "incomplete callee %s: only recovered return paths considered" % ins.callee)
    for ea in unresolved:
        ctx.note(ea, "unresolved control flow: unknown path excluded; potential effects %s" % ("ignored (no state fabricated)" if CONFIG["unresolved_jump_effects"]=="ignore" else "unresolved (no state fabricated)"))
    inherited = bool(incomplete_calls) or bool(getattr(ctx, "incomplete_calls", ()))
    res = Result()
    res.incomplete = bool(unresolved) or inherited
    res.local_incomplete = bool(unresolved)
    res.worklist_visits = guard
    res.func = func
    res.packed_states = states
    res.states = ProjectedStates(states)
    res.packed_exit = packed_exit
    res.joins = set(ea for ea, ps in preds.items() if len(ps) >= 2 and ea in states)
    res.notes = sorted(ctx.notes)
    res.unreachable = [ea for ea in func.order if ea not in states]
    res.exit_state = exit_state
    res.absolute = False
    # never returns: no reachable return and no terminator we could not follow
    res.noreturn = exit_state is None and not res.incomplete
    kept = [r for r in range(4) if exit_state is not None and
            exit_state.regs.get(r) == ("arg", "r%d" % r)]
    res.summary = (Summary(exit_state.p, exit_state.b, exit_state.regs.get(0), exit_state.nv,
                           exit_state.fx, kept, incomplete=res.incomplete)
                   if exit_state is not None else None)
    return res



# ============================================================================
# Production: reusable CFG and on-demand context evaluation.
# ============================================================================
def _linear_leaf(func):
    """Only a single unconditional path to an ordinary BX LR return.

    Refuse loops, calls, unknown control transfers and alternate paths.
    Trailing alignment instructions need not belong to the reachable path.
    """
    ea, seen, path = func.entry, set(), []
    while ea in func.insns and ea not in seen:
        ins = func.insns[ea]
        if ins.cond or ins.is_call or ins.unresolved_exit:
            return None
        seen.add(ea); path.append(ins)
        if ins.is_return:
            return path if ins.mn == 'bx' and ins.ops == [('reg', 14)] else None
        if len(ins.succs) != 1:
            return None
        ea = ins.succs[0]
    return None


def _leaf_dependencies(path):
    """Conservative read-before-def check for a small, explicit opcode subset.

    Unknown operand forms and instructions disable projection altogether.
    Include incoming caller-clobbered registers that survive to the exit:
    they are observable by the caller, even if unused inside this function.
    """
    if path is None:
        return set(range(13))
    used, defined = set(), set()
    for ins in path:
        mn, ops = ins.mn, ins.ops
        dst = None
        if mn in ('mov', 'movs', 'movw', 'mvn', 'ldr', 'ldrb', 'ldrh', 'ldrsb', 'ldrsh', 'mrs') + EXPR_UNARY and len(ops) == 2 and ops[0][0] == 'reg':
            dst = ops[0][1]
            src = ops[1:]
        elif mn in BINOPS and len(ops) in (2,3) and ops[0][0] == 'reg':
            dst = ops[0][1]; src = ops if len(ops) == 2 else ops[1:]
        elif mn == 'movt' and len(ops) == 2 and ops[0][0] == 'reg':
            dst = ops[0][1]; src = ops
        elif mn in ('str', 'strb', 'strh', 'msr', 'cpsid', 'cpsie', 'nop', 'dmb', 'dsb', 'isb', 'bx', 'cmp', 'cmn', 'tst', 'teq'):
            src = ops
        else:
            return set(range(13))
        for op in src:
            if op[0] in ('reg', 'shifted', 'mem'):
                reads = (op[1],)
            elif op[0] == 'memx':
                reads = op[1:3]
            elif op[0] in ('imm', 'lit', 'special', 'cpsflags'):
                reads = ()
            else:
                return set(range(13))
            used.update(r for r in reads if r not in defined)
        if dst is not None:
            defined.add(dst)
    used.update(r for r in CALL_CLOBBERED if r not in defined)
    return used & set(range(13))


def _opaque_saved_registers(func):
    """Prove a simple private save frame under the existing stack model.

    Entry PUSH, matching terminal POP PC, no other accesses to the stack
    pointer, no paths back to the PUSH. This is NOT general alias analysis:
    the evaluator starts each frame with fresh SP and drops incoming SP
    tokens, and does not track general memory or cross-frame aliases.
    """
    first = func.insns.get(func.entry)
    if (first is None or first.mn != 'push' or first.cond or len(first.ops) != 1
            or first.ops[0][0] != 'reglist'):
        return set()
    saved = tuple(sorted(first.ops[0][1]))
    if not saved or 14 not in saved or any(r not in tuple(range(13))+(14,) for r in saved):
        return set()
    expected = tuple(15 if r == 14 else r for r in saved)
    returns = 0
    for ins in func.insns.values():
        if func.entry in ins.succs or ins.unresolved_exit:
            return set()
        if ins is first:
            continue
        if ins.mn == 'pop':
            if (ins.cond or not ins.is_return or ins.succs or len(ins.ops) != 1 or
                    ins.ops[0][0] != 'reglist' or tuple(sorted(ins.ops[0][1])) != expected):
                return set()
            returns += 1
            continue
        if ins.mn == 'push' or ins.is_return or any(
                (o[0] in ('reg','regwb','mem','memwb','shifted') and o[1] == 13) or
                (o[0] == 'memx' and 13 in o[1:3]) or
                (o[0] == 'reglist' and 13 in o[1]) or
                (o[0] == 'special' and o[1] in ('MSP','PSP','SP','CONTROL'))
                for o in ins.ops):
            return set()
    return set(saved) & set(range(4,12)) if returns else set()


def _cfg_leaf_dependencies(func, callee_deps=None):
    """Conservative must-definition analysis for leaf and resolved-call CFGs.

    A register is an entry input if it can be read before a definite write,
    or if a caller-clobbered value can survive a recovered return. All
    reachable edges are considered, even infeasible ones. Predicated writes
    never establish a definite definition. Unsupported operands, instructions
    or control transfers retain the old all-register projection.
    """
    all_regs = set(range(13))
    # A6.1 deliberately leaves the old linear/straight-line path untouched.
    # No interprocedural projection, even for unreachable call instructions.
    if callee_deps is None:
        if any(ins.is_call for ins in func.insns.values()):
            return all_regs
        if not any(len(ins.succs) > 1 or any(t <= ins.ea for t in ins.succs)
                   for ins in func.insns.values()):
            return all_regs
    # Only omit pure prologue-save reads in a deliberately narrow frame
    # shape. No explicit SP references, no other stack operations, and every
    # return restores the same layout. Callee-saved exit registers are not
    # consumed by _call (existing ABI assumption). Caller-clobbered saves
    # still count as reads, and all other reads remain dependencies.
    saved_only = _opaque_saved_registers(func) if callee_deps is not None else set()
    transfers = {}
    pending = [func.entry]
    while pending:
        ea = pending.pop()
        if ea in transfers:
            continue
        ins = func.insns.get(ea)
        if ins is None or ins.unresolved_exit:
            return all_regs
        mn, ops = ins.mn, ins.ops
        reads, writes = set(), set()
        src = ops
        def reg(op):
            return len(op) == 2 and op[0] == 'reg' and type(op[1]) is int and 0 <= op[1] <= 14
        def read(op):
            k = op[0]
            if k in ('reg','shifted','mem','memwb'):
                if len(op) < 2 or type(op[1]) is not int or not 0 <= op[1] <= 14:
                    return False
                if k == 'shifted' and (len(op) != 4 or type(op[3]) is not int): return False
                if k == 'mem' and (len(op) != 3 or type(op[2]) is not int): return False
                if k == 'memwb' and (len(op) != 4 or type(op[2]) is not int or op[3] not in ('pre','post')): return False
                reads.add(op[1])
                if k == 'memwb': writes.add(op[1])
                return True
            if k == 'memx' and len(op) == 4 and type(op[3]) is int and all(type(r) is int and 0 <= r <= 14 for r in op[1:3]):
                reads.update(op[1:3]); return True
            return k in ('imm','lit','special','cpsflags','target')
        if ins.is_call:
            if (callee_deps is None or ins.callee not in callee_deps or
                    ins.callee in CONFIG['mask_neutral'] or (ops and (len(ops) != 1 or ops[0][0] != 'target'))):
                return all_regs
            # _call reads R0-R3 even when not required by callee projection,
            # to detect a pointer into the caller's stack frame. It replaces
            # every caller-clobbered register on recovered returns, preserving
            # the rest. Conditional calls cannot establish must-definitions.
            reads.update(callee_deps[ins.callee]); reads.update(range(4))
            writes.update(CALL_CLOBBERED); src = ()
        elif mn in ('mov','movs','movw','mvn','ldr','ldrb','ldrh','ldrsb','ldrsh','mrs') + EXPR_UNARY:
            if len(ops) != 2 or not reg(ops[0]): return all_regs
            writes.add(ops[0][1]); src = ops[1:]
        elif mn in BINOPS:
            if len(ops) not in (2,3) or not reg(ops[0]): return all_regs
            writes.add(ops[0][1]); src = ops if len(ops) == 2 else ops[1:]
        elif mn == 'movt':
            if len(ops) != 2 or not reg(ops[0]) or ops[1][0] != 'imm': return all_regs
            writes.add(ops[0][1]); src = ops
        elif mn in ('push','pop'):
            if len(ops) != 1 or ops[0][0] != 'reglist': return all_regs
            lst = ops[0][1]
            if not lst or any(type(r) is not int or not 0 <= r <= 15 or r == 13 for r in lst): return all_regs
            if mn == 'push':
                if 15 in lst: return all_regs
                reads.update(r for r in lst if r not in saved_only)
            else:
                writes.update(r for r in lst if r != 15)
                if (15 in lst) != bool(ins.is_return): return all_regs
            reads.add(13); writes.add(13); src = ()
        elif callee_deps is not None and mn == 'ubfx':
            # The evaluator currently treats this as an unknown destination
            # write. Include the source conservatively; no transfer change.
            if len(ops) != 4 or not reg(ops[0]) or not reg(ops[1]) or any(o[0] != 'imm' for o in ops[2:]): return all_regs
            writes.add(ops[0][1]); src = ops[1:]
        elif mn in ('cbz','cbnz'):
            if len(ops) != 2 or not reg(ops[0]) or ops[1][0] != 'target': return all_regs
        elif mn == 'b' or (mn.startswith('b') and mn[1:] in CONDS):
            if len(ops) != 1 or ops[0][0] != 'target' or ins.is_return: return all_regs
        elif mn == 'bx':
            if not ins.is_return or ops != [('reg',14)]: return all_regs
        elif mn in ('str','strb','strh','msr','cpsid','cpsie','nop','dmb','dsb','isb','cmp','cmn','tst','teq') or mn in ITSET:
            pass
        else:
            return all_regs
        if any(o[0] == 'memwb' for o in src) and mn not in ('ldr','ldrb','ldrh','ldrsb','ldrsh','str','strb','strh'): return all_regs
        if not all(read(o) for o in src): return all_regs
        if ins.is_return and not ins.is_call and mn not in ('bx','pop'): return all_regs
        if not ins.succs and not ins.is_return: return all_regs
        if any(t not in func.insns for t in ins.succs): return all_regs
        transfers[ea] = (reads & all_regs, (writes & all_regs) if not ins.cond else set())
        pending.extend(ins.succs)
    # Intersection over predecessors: a value is definitely defined only if
    # every path to this instruction overwrote its entry value. The entry
    # retains the empty boundary even when a back edge targets it.
    incoming = {func.entry: set()}
    todo = [func.entry]
    while todo:
        ea = todo.pop()
        after = incoming[ea] | transfers[ea][1]
        for target in func.insns[ea].succs:
            old = incoming.get(target)
            merged = after if old is None else old & after
            if old is None or merged != old:
                incoming[target] = merged
                todo.append(target)
    used = set()
    for ea,(reads,writes) in transfers.items():
        used.update(reads - incoming[ea])
        if func.insns[ea].is_return:
            used.update(set(CALL_CLOBBERED) - (incoming[ea] | writes))
    return used & all_regs


class FunctionPlan:
    """Shared normalized CFG, with conservative input dependency reduction."""
    def __init__(self, func, callee_deps=None):
        self.func = func
        self.linear = _linear_leaf(func)
        self.input_regs = frozenset(_leaf_dependencies(self.linear) if self.linear is not None else _cfg_leaf_dependencies(func, callee_deps))
        if _D6_MEMORY is not None:
            self.input_regs = (frozenset(range(13)) if _D63_LIVENESS is None else
                               frozenset(range(13)) & _D63_LIVENESS.live.get(func.name, {}).get(func.entry, frozenset(range(16))))
        self.entry_dependencies = ('PRIMASK', 'BASEPRI', 'NVIC') + tuple(
            'r%d' % r for r in sorted(self.input_regs))
        self.call_sites = tuple(ea for ea in func.order if func.insns[ea].is_call)
        self.template_checked = False
        self.template = None

    def project_entry(self, st):
        # Absolute memory makes saved-register contents potentially observable.
        # Do not apply the older private-frame projection in this experiment.
        if _D6_MEMORY is not None:
            state = State(st.p, st.b, dict(st.regs), st.mem, st.nv, st.fx)
            return state if _D63_LIVENESS is None else _D63_LIVENESS.project(self.func.name, self.func.entry, state)
        regs = dict(st.regs)
        for r in set(range(13)) - self.input_regs:
            regs[r] = VALUE_TOP
        return State(st.p, st.b, regs, st.mem, st.nv, st.fx)

    def compact_template(self):
        """Cache fixed mask/NVIC transformations at each instruction.

        Only constant register assignments, fixed stores, mask toggles and
        no-ops are eligible. No memory loads (except literals), calls, or
        conditional operations. All other functions use their original CFG.
        """
        if self.template_checked:
            return self.template
        self.template_checked = True
        if not self.linear:
            return None
        allowed = {'mov', 'movs', 'movw', 'movt', 'ldr', 'str', 'strb', 'strh',
                   'cpsid', 'cpsie', 'nop', 'dmb', 'dsb', 'isb', 'bx'}
        if any(i.mn not in allowed for i in self.linear):
            return None
        st = initial_state()
        st.regs.update({r: ('arg', 'r%d' % r) for r in range(13)})
        st.regs[14] = VALUE_TOP
        st = self.project_entry(st)
        ctx = Ctx(func_name=self.func.name, absolute=True)
        # Validate each operation with the symbolic entry; no dependency on
        # caller values is permitted in store destinations or data.
        for ins in self.linear:
            ops = ins.ops
            if ins.mn in ('mov', 'movs', 'movw', 'movt', 'ldr'):
                if len(ops) != 2 or ops[0][0] != 'reg' or ops[0][1] >= 13 or ops[1][0] != ('lit' if ins.mn == 'ldr' else 'imm'):
                    return None
                if ins.mn == 'movt' and st.regs[ops[0][1]][0] != 'c':
                    return None
            elif ins.mn in ('str', 'strb', 'strh'):
                if len(ops) != 2 or ops[0][0] != 'reg' or ops[1][0] not in ('mem', 'memx'):
                    return None
                kind, addr = store_target(st.regs, ops[1])
                if kind != 'addrs' or len(addr) != 1 or _val(st.regs, ops[0])[0] != 'c':
                    return None
            st = step_unconditional(ins, st, ctx)
        self.template = analyze(self.func, context=Ctx(func_name=self.func.name, absolute=True),
                                entry_state=self.project_entry(State(
                                    frozenset([('entry', PRIMASK)]), frozenset([('entry', BASEPRI)]),
                                    {**{r: ('arg', 'r%d' % r) for r in range(13)}, 13: ('sp', 0), 14: VALUE_TOP})))
        return self.template

    def instantiate_template(self, entry):
        if _D6_MEMORY is not None:
            return None  # templates do not transfer ordinary memory
        template = self.compact_template()
        if template is None:
            return None
        def bind(st):
            regs = {r: entry.regs.get(int(v[1][1:]), VALUE_TOP) if v[0] == 'arg' else v
                    for r, v in st.regs.items()}
            return State(subst_set(PRIMASK, st.p, entry), subst_set(BASEPRI, st.b, entry),
                         regs, {}, subst_nv(st.nv, entry.nv), {})
        result = Result()
        result.__dict__.update(template.__dict__)
        result.packed_states = {ea: CorrelatedState([bind(p.single)]) for ea,p in template.packed_states.items()}
        result.states = ProjectedStates(result.packed_states)
        result.packed_exit = CorrelatedState([bind(template.packed_exit.single)])
        result.exit_state = result.packed_exit.single
        e = result.exit_state
        result.summary = Summary(e.p, e.b, e.regs.get(0), e.nv, incomplete=result.incomplete)
        result.worklist_visits = 0
        result.absolute = True
        return result


class ContextLimitError(RuntimeError):
    pass


class _ContextExpanded(Exception):
    """Restart evaluation after a generalized entry grows."""
    pass


class FunctionInstance:
    def __init__(self, ident, plan, entry, generalized=False):
        self.id, self.plan, self.entry = ident, plan, entry
        self.generalized = generalized
        self.callers = set()  # (parent instance id, call instruction); root = (None, None)
        self.result = None


# Experimental, opt-in overflow partition. Route by original projected input,
# never by the widened bucket entry. Reserve both buckets in the existing cap.
_NVIC_OVERFLOW = False

def nvic_input_complete(nv):
    for irq in range(CONFIG['irq_count']):
        en, pr = nv_get(nv, irq)
        if len(en) != 1 or not en <= {'on', 'off'} or len(pr) != 1 or next(iter(pr))[0] != 'c':
            return False
    return True


class ContextEvaluator:
    """On-demand bounded contexts. One reserved overflow slot per function.

    Exact context identities remain allocated; overflow inputs are joined in
    one monotonically growing entry. On growth, invalidate that result and
    transitive consumers of its return (including historical worklist calls).
    Replay requested roots using unaffected cached results. Recursion-sensitive
    call graph regions are conservatively invalidated on every restart because
    their assumed returns can depend on the active call stack.
    """
    def __init__(self, funcs, max_contexts=32, max_restarts=512):
        if type(max_contexts) is not int or max_contexts < 1:
            raise ValueError('max_contexts must be a positive integer')
        if type(max_restarts) is not int or max_restarts < 0:
            raise ValueError('max_restarts must be a nonnegative integer')
        self.funcs = funcs
        self.max_contexts = max_contexts
        self.max_restarts = max_restarts
        self.plans = {}
        self._plan_inputs = {}
        self.instances = {}
        self.cache = {}
        self.generalized = {}
        self.roots = {}
        self.active = set()
        self.counts = {}
        self.cache_hits = 0
        self.template_hits = 0
        self.restarts = 0
        self.failed = False
        self._expanded_id = None
        self._root_instances = {}
        self._visible_ids = set()
        self._recursion_sensitive = None
        self.invalidated_results = 0
        self.retained_results = 0
        self.computed_results = 0

    @property
    def completed_instances(self):
        # Allocated but no longer reached contexts may remain reserved after
        # a restart. Never expose their old results as current observations.
        if self.failed:
            raise RuntimeError('evaluation failed; no completed results available')
        return {i: self.instances[i] for i in sorted(self._visible_ids)}

    @staticmethod
    def _dependencies(inst):
        if inst.result is not None:
            for (ea, _), (child, _) in getattr(inst.result, 'call_events', {}).items():
                if child is not None:
                    yield ea, child

    def _cycle_sensitive_names(self):
        # Iteratively remove functions with no remaining outgoing edge. The
        # remainder is precisely the functions that can reach a call cycle.
        # Use the complete recovered call graph, not just observed calls.
        if self._recursion_sensitive is None:
            graph = {n: {i.callee for i in f.insns.values()
                         if i.is_call and i.callee in self.funcs}
                     for n, f in self.funcs.items()}
            safe = set()
            while True:
                new = safe | {n for n, children in graph.items() if children <= safe}
                if new == safe:
                    break
                safe = new
            self._recursion_sensitive = set(graph) - safe
        return self._recursion_sensitive

    def _invalidate_expansion(self):
        if self._expanded_id is None:
            raise RuntimeError('restart without expanded context')
        # Do not use caller display metadata: partial evaluations can add
        # callers, and historical worklist effects must also be dependencies.
        reverse = {}
        for ident, inst in self.instances.items():
            for _, child in self._dependencies(inst):
                reverse.setdefault(child, set()).add(ident)
        cyclic = self._cycle_sensitive_names()
        affected = {self._expanded_id} | {i for i, x in self.instances.items()
                                        if x.result is not None and x.plan.func.name in cyclic}
        pending = list(affected)
        while pending:
            for parent in reverse.get(pending.pop(), ()):
                if parent not in affected:
                    affected.add(parent)
                    pending.append(parent)
        for ident, inst in self.instances.items():
            if inst.result is not None:
                if ident in affected:
                    inst.result = None
                    self.invalidated_results += 1
                else:
                    self.retained_results += 1
            inst.callers.clear()
        self._expanded_id = None
        self._visible_ids.clear()

    def _publish(self):
        # Rebuild provenance from the successful replay, not cached callers
        # from abandoned epochs. Historical calls in successful results count.
        for inst in self.instances.values():
            inst.callers.clear()
        seen = set()
        pending = list(set(self._root_instances.values()))
        for ident in pending:
            self.instances[ident].callers.add((None, None))
        while pending:
            ident = pending.pop()
            if ident in seen:
                continue
            inst = self.instances[ident]
            if inst.result is None:
                raise RuntimeError('reachable context has no completed result')
            seen.add(ident)
            for ea, child in self._dependencies(inst):
                self.instances[child].callers.add((ident, ea))
                pending.append(child)
        self._visible_ids = seen

    def plan(self, name):
        if name in self.plans:
            return self.plans[name]
        # Compute static dependencies bottom-up without allocating function
        # plans for unreached callees. Cyclic regions stay conservative.
        cyclic = self._cycle_sensitive_names()
        pending = [(name, False)]
        while pending:
            n, ready = pending.pop()
            if n in self._plan_inputs:
                continue
            fn = self.funcs[n]
            calls = {i.callee for i in fn.insns.values() if i.is_call}
            if not calls or n in cyclic or not calls <= self.funcs.keys() or calls.intersection(CONFIG['mask_neutral']):
                self._plan_inputs[n] = None
            elif ready:
                self._plan_inputs[n] = {c: (self.plans[c].input_regs if c in self.plans else
                    frozenset(_leaf_dependencies(path) if (path := _linear_leaf(self.funcs[c])) is not None else
                    _cfg_leaf_dependencies(self.funcs[c], self._plan_inputs[c]))) for c in calls}
            else:
                pending.append((n, True))
                pending.extend((c, False) for c in sorted(calls) if c not in self._plan_inputs)
        self.plans[name] = FunctionPlan(self.funcs[name], self._plan_inputs[name])
        return self.plans[name]

    @staticmethod
    def entry_for(st):
        if _D6_MEMORY is not None:
            regs = {r: st.regs.get(r, VALUE_TOP) for r in range(14)}
            regs[14] = VALUE_TOP
            return State(st.p, st.b, regs, st.mem, st.nv, {})
        regs = {r: st.regs.get(r, VALUE_TOP) for r in range(13)}
        regs = {r: VALUE_TOP if v[0] == 'sp' else v for r, v in regs.items()}
        regs[13] = ('sp', 0)
        regs[14] = VALUE_TOP
        return State(st.p, st.b, regs, {}, st.nv, {})

    def evaluate_root(self, name, entry):
        if self.failed:
            raise RuntimeError('evaluator previously failed; create a fresh evaluator')
        if entry.fx:
            raise ValueError('context evaluation accepts current states, not deferred effects')
        if getattr(_D6_MEMORY, "relative_stack", False):
            entry = _D6_MEMORY.seed_root(entry)
        entry = self.plan(name).project_entry(self.entry_for(entry))
        key = (name, entry.key())
        self.roots[key] = (name, entry)
        try:
            try:
                result = self._evaluate(name, entry, (None, None))
                self._root_instances[key] = result.id
                self._publish()
                return result
            except _ContextExpanded:
                pass
            while True:
                self.restarts += 1
                if self.restarts > self.max_restarts:
                    raise ContextLimitError('generalized contexts did not stabilize within restart budget')
                self._invalidate_expansion()
                try:
                    results = {k: self._evaluate(n, e, (None, None)) for k,(n,e) in self.roots.items()}
                    self._root_instances = {k: inst.id for k, inst in results.items()}
                    self._publish()
                    return results[key]
                except _ContextExpanded:
                    continue
        except Exception:
            self.failed = True
            self._visible_ids.clear()
            for inst in self.instances.values():
                inst.result = None
                inst.callers.clear()
            raise

    def _new_instance(self, name, entry, generalized=False):
        inst = FunctionInstance(len(self.instances) + 1, self.plan(name), entry, generalized)
        self.instances[inst.id] = inst
        self.counts[name] = self.counts.get(name, 0) + 1
        return inst

    def _evaluate(self, name, entry, caller):
        entry = self.plan(name).project_entry(entry)
        key = (name, entry.key())
        inst = self.cache.get(key)
        if inst is None:
            partition = _NVIC_OVERFLOW and self.max_contexts >= 2
            reserved = 2 if partition else 1
            overflow_key = (name, nvic_input_complete(entry.nv)) if partition else name
            if self.counts.get(name, 0) < self.max_contexts - reserved:
                inst = self._new_instance(name, entry)
                self.cache[key] = inst
            else:
                inst = self.generalized.get(overflow_key)
                if inst is None:
                    inst = self._new_instance(name, entry, generalized=True)
                    self.generalized[overflow_key] = inst
                else:
                    joined = join_state(inst.entry, entry)
                    if joined.key() != inst.entry.key():
                        inst.entry = joined
                        self._expanded_id = inst.id
                        raise _ContextExpanded()
        inst.callers.add(caller)
        if inst.result is not None:
            self.cache_hits += 1
            return inst
        self.active.add(name)
        self.computed_results += 1
        try:
            inst.result = inst.plan.instantiate_template(inst.entry)
            if inst.result is not None:
                self.template_hits += 1
                inst.result.generalized_dependency = False
            else:
                ctx = Ctx(func_name=name, absolute=True)
                ctx.incomplete_calls = set()
                ctx.generalized_calls = set()
                ctx.coverage_flags = set()
                ctx.call_events = {}
                ctx.call_handler = lambda ins, st, c: self._call(inst, ins, st, c)
                inst.result = analyze(inst.plan.func, context=ctx, entry_state=inst.entry)
                inst.result.generalized_dependency = bool(ctx.generalized_calls)
                inst.result.coverage_flags = frozenset(ctx.coverage_flags)
                inst.result.call_events = ctx.call_events
            inst.result.coverage_flags = frozenset(getattr(inst.result, 'coverage_flags', ())) | (
                frozenset(['unresolved_control_flow']) if inst.result.local_incomplete else frozenset())
            inst.result.absolute = True
            inst.result.generalized_context = inst.generalized
            if inst.generalized:
                inst.result.notes = sorted(inst.result.notes + [(inst.plan.func.entry, 'generalized context: overflow inputs merged; call-specific precision may be lost')])
            return inst
        finally:
            self.active.remove(name)

    def _call(self, parent, ins, st, ctx):
        name = ins.callee
        neutral = (name in CONFIG['mask_neutral'] or
                   (name is None and ctx.func_name in CONFIG['mask_neutral']))
        if neutral or name not in self.funcs or name in self.active:
            # No legacy summary substitution or deferred-effect replay in the
            # production path. These calls have an assumed continuation only.
            flag = ('interrupt_neutral_assumption' if neutral else
                    'recursive_assumed_return' if name in self.active else
                    'unresolved_call_assumed_return')
            ctx.call_events[(ins.ea, st.key())] = (None, flag)
            ctx.coverage_flags.add(flag)
            ctx.incomplete_calls.add(ins.ea)
            reason = ('configured mask-neutral assumption' if neutral else
                      'recursive dependency' if name in self.active else 'unresolved or external call')
            policy = CONFIG['recursive_call_effects'] if name in self.active else CONFIG['unresolved_call_effects']
            preserve = neutral or policy == 'ignore'
            ctx.note(ins.ea, '%s: assumed return; %s' % (reason,
                     'PRIMASK/BASEPRI/NVIC assumed unchanged (effects ignored)' if preserve else 'PRIMASK/BASEPRI/NVIC effects unresolved'))
            regs = dict(st.regs)
            for r in CALL_CLOBBERED:
                regs[r] = VALUE_TOP
            mem = {} if _D6_MEMORY is not None or any(st.regs.get(r, VALUE_TOP)[0] == 'sp' for r in range(4)) else st.mem
            if preserve:
                return (State(st.p, st.b, regs, mem, st.nv, {}),)
            top = frozenset([VALUE_TOP])
            return (State(top, top, regs, mem, nv_unknown(st.nv, reason), {}),)
        child_entry = self.entry_for(st)
        preserved_memory = {}
        memory_footprint = None
        if _D63_LIVENESS is not None and _D6_MEMORY is not None:
            if hasattr(_D63_LIVENESS, "split_call"):
                child_entry, preserved_memory, memory_footprint = _D63_LIVENESS.split_call(name, child_entry)
            else:
                child_entry, preserved_memory = _D63_LIVENESS.split(name, child_entry)
        child = self._evaluate(name, child_entry, (parent.id, ins.ea))
        result = child.result
        ctx.call_events[(ins.ea, st.key())] = (child.id, "evaluated")
        ctx.coverage_flags.update(result.coverage_flags)
        if child.generalized or result.generalized_dependency:
            ctx.generalized_calls.add(ins.ea)
            ctx.note(ins.ea, "callee %s depends on generalized overflow context" % name)
        if result.incomplete:
            ctx.incomplete_calls.add(ins.ea)
            ctx.note(ins.ea, 'incomplete callee %s: coverage limited; see callee diagnostics' % name)
        if result.packed_exit is None:
            ctx.note(ins.ea, 'callee %s has no recovered return; executed continuation excluded' % name)
            return ()
        # Apply each correlated exit to its own caller. Keep the caller frame
        # and callee-saved registers under the existing ABI assumptions.
        mem = {} if any(st.regs.get(r, VALUE_TOP)[0] == 'sp' for r in range(4)) else st.mem
        outputs = []
        for exit in result.packed_exit.expand():
            regs = dict(st.regs)
            for r in CALL_CLOBBERED:
                value = exit.regs.get(r, VALUE_TOP) if r != 14 else VALUE_TOP
                regs[r] = VALUE_TOP if value[0] == 'sp' and not getattr(_D6_MEMORY, 'relative_stack', False) else value
            if _D6_MEMORY is not None:
                # Matched call return: propagate the callee's memory, not the
                # caller's stale snapshot. ABI preservation is still assumed.
                regs[13] = exit.regs.get(13, VALUE_TOP)
                restored = (_D63_LIVENESS.restore(exit.mem, preserved_memory, memory_footprint)
                            if hasattr(_D63_LIVENESS, "restore") else {**preserved_memory, **exit.mem})
                outputs.append(State(exit.p, exit.b, regs, restored, exit.nv, {}))
            else:
                outputs.append(State(exit.p, exit.b, regs, mem, exit.nv, {}))
        return tuple(outputs)


def unknown_entry_state():
    """Independent root, not assumed to have hardware-reset state."""
    top = frozenset([VALUE_TOP])
    return State(top, top, {}, {}, nv_unknown(nv_reset_state(), 'unknown root entry'))


def vector_roots(words, by_entry, valid):
    """Use the configured external-vector range; never infer a default handler
    by frequency. A valid reset remains usable even with no external entries.
    Stops at the first nonzero implausible external vector; report that gap.
    """
    notes = []
    if len(words) < 2 or not (words[1] & 1 and valid(words[1])):
        return None, (), ['no valid reset vector; vector roots unavailable']
    reset = by_entry.get(words[1] & ~1)
    if reset is None:
        notes.append('reset vector is not an extracted function')
    if len(words) < 16 + CONFIG['irq_count']:
        notes.append('vector table shorter than configured external IRQ range')
    handlers = set()
    for irq, word in enumerate(words[16:16 + CONFIG['irq_count']]):
        if not word:
            continue
        if not (word & 1 and valid(word)):
            notes.append('invalid external vector at IRQ %d; later entries not scanned' % irq)
            break
        fn = by_entry.get(word & ~1)
        if fn is None:
            notes.append('IRQ %d handler 0x%08X is not an extracted function' % (irq, word & ~1))
        else:
            fn.isr = True
            handlers.add(fn.name)
    return reset.name if reset else None, tuple(sorted(handlers)), notes


def evaluate_firmware(funcs, reset_name=None, isr_names=(), mode=None):
    """One production evaluator. Every requested root is recorded with its
    provenance. No legacy analyze_all/analyze_absolute or fx replay here.
    """
    mode = CONFIG['mode'] if mode is None else mode
    if mode not in ('absolute', 'relative'):
        raise ValueError('unknown analysis mode: %s' % mode)
    ev = ContextEvaluator(funcs, CONFIG['max_contexts'], CONFIG['max_restarts'])
    requested = []
    if mode == 'absolute':
        if reset_name in funcs:
            zero = frozenset([C(0)])
            regs = {13: C(_D6_MEMORY.root_sp[reset_name])} if _D6_MEMORY is not None and reset_name in _D6_MEMORY.root_sp else {}
            requested.append((reset_name, State(zero, zero, regs, {}, nv_reset_state()), 'hardware-reset root'))
        for name in sorted(set(isr_names)):
            if name in funcs:
                requested.append((name, unknown_entry_state(), 'external ISR root; incoming state unknown'))
        for name in CONFIG['entry_functions']:
            if name not in funcs:
                raise ValueError('configured entry function not found: %s' % name)
            requested.append((name, unknown_entry_state(), 'configured root; incoming state unknown'))
    if not requested:
        for name in sorted(funcs, key=lambda n: funcs[n].entry):
            requested.append((name, unknown_entry_state(), 'standalone unknown-entry root (no execution context established)'))
    labels = {}
    for name, state, label in requested:
        inst = ev.evaluate_root(name, state)
        labels.setdefault(inst.id, set()).add(label)
    return ev, labels


def context_checkpoint_text(ev, root_labels, root_notes=()):
    """Minimal instance-aware text for migration; final schema is Phase 6F."""
    out = ['Context-specific IRQ reconstruction — Phase 6C/E checkpoint',
           'Recovered CFG paths only; assumed returns and generalization may reduce precision.',
           'ASSUMPTION: fixed PRIGROUP=%d, priority bits=%d; no asynchronous ISR effects or full preemption verdict.' % (CONFIG['prigroup'], CONFIG['prio_bits']),
           'Interrupt-neutral whitelist (assumed PRIMASK/BASEPRI/NVIC unchanged): %s' % ', '.join(CONFIG['mask_neutral']),
           'Known limitation: the default __libc_init_array assumption may miss constructor effects.',
           'States are before the indicated instruction. Context limits: %d per function, %d alternatives per point.' % (ev.max_contexts, CONFIG['max_alternatives'])]
    out.extend('root note: ' + n for n in root_notes)
    instances = ev.completed_instances
    for ident, inst in sorted(instances.items()):
        res = inst.result
        out.append('')
        out.append('instance %d%s: %s' % (ident, ' (generalized)' if inst.generalized else '', inst.plan.func.name))
        for label in sorted(root_labels.get(ident, ())):
            out.append('  root: ' + label)
        for parent, ea in sorted((c for c in inst.callers if c[0] is not None)):
            out.append('  caller instance %d @ 0x%08X' % (parent, ea))
        out.append('  entry: ' + mask_line(inst.entry) + ' | raw NVIC: ' + raw_nvic_text(inst.entry))
        if res.coverage_flags:
            out.append('  coverage flags: ' + ', '.join(sorted(res.coverage_flags)))
        if res.generalized_dependency:
            out.append('  WARNING: depends on generalized context')
        lines, _ = report_lines(res)
        out.extend(lines)
    reached = {i.plan.func.name for i in instances.values()}
    missing = sorted(set(ev.funcs) - reached)
    out.append('\nFunctions with no evaluated instance: %d%s' % (len(missing), ': ' + ', '.join(missing) if missing else ''))
    return '\n'.join(out)


def analyze_all(funcs, use_summaries=True):
    """funcs: dict name -> Func. Callee-first order so summaries exist."""
    results = {}
    summaries = {}
    visiting, done = set(), set()

    def visit(name):
        if name in done or name in visiting or name not in funcs:
            return
        visiting.add(name)
        for c in sorted(funcs[name].callees()):
            visit(c)
        visiting.discard(name)
        res = analyze(funcs[name], summaries if use_summaries else None)
        results[name] = res
        if res.summary is not None:
            summaries[name] = res.summary
        elif res.noreturn:
            summaries[name] = "noreturn"
        elif res.incomplete:
            summaries[name] = "incomplete_no_return"
        done.add(name)

    for name in sorted(funcs, key=lambda n: funcs[n].entry):
        visit(name)
    return results


# ============================================================================
# CORE: Stage 2 - absolute values by propagating entry states down the call graph
# ============================================================================
def merge_arg(a, b):
    """Use the same bounded join for arguments as for local registers."""
    return join_value(a, b)


def fmt_reg(v):
    if v[0] == "c":
        return "0x%X" % v[1]
    if v[0] == "anyof":
        return "{" + "|".join(sorted(fmt_reg(m) for m in v[1])) + "}"
    if v[0] == "entry":
        return "entry(%s)" % v[1]
    if v[0] == "arg":
        return "arg(%s)" % v[1]
    if v[0] == "x":
        return fmt_expr(v)
    return "unresolved(%s)" % v[1]


def analyze_absolute(funcs, rel_results, roots, isr_roots=()):
    """roots: dict function name -> (primask_set, basepri_set) absolute entry
    state (Reset_Handler and the ISR handlers). A function's entry state is the
    join over every call site that reaches it from a root; argument registers
    r0-r3 retain bounded concrete alternatives. Mask values remain sets.

    NVIC state: Reset_Handler starts from the reset state (all IRQs disabled,
    priority 0). An ISR can run at any time, so the entry NVIC state of every
    name in isr_roots is the join of the NVIC state at EVERY analysed point
    (kept up to date until it stops changing).

    Functions no root reaches get no absolute result. Returns (results,
    entry_states); entry state = (primask_set, basepri_set, {reg: value}, nvic)."""
    summaries = {}
    for n, r in rel_results.items():
        if r.summary is not None:
            summaries[n] = r.summary
        elif getattr(r, "noreturn", False):
            summaries[n] = "noreturn"
        elif getattr(r, "incomplete", False):
            summaries[n] = "incomplete_no_return"
    isr_roots = set(isr_roots)
    reset_nv = nv_reset_state()
    G = dict(reset_nv)                    # NVIC state joined over the whole program
    entry, results, work = {}, {}, []
    for n, st in roots.items():
        if n in funcs:
            entry[n] = (st[0], st[1], {}, G if n in isr_roots else reset_nv)
            work.append(n)
    guard = 0
    while work:
        guard += 1
        if guard > 100000:
            raise RuntimeError("interprocedural propagation did not converge")
        n = work.pop(0)
        f = funcs[n]
        res = analyze(f, summaries, init=entry[n])
        results[n] = res
        # keep the program-wide NVIC join current; ISRs see it at entry
        G2 = G
        for st in res.states.values():
            if st.nv != G2:
                G2 = join_nv(G2, st.nv)
        if G2 != G:
            G = G2
            for isr in isr_roots:
                if isr in entry and entry[isr][3] != G:
                    entry[isr] = (entry[isr][0], entry[isr][1], entry[isr][2], G)
                    if isr not in work:
                        work.append(isr)
        for ea in f.order:
            ins = f.insns[ea]
            if not (ins.is_call and ins.callee in funcs and ea in res.states):
                continue
            g = ins.callee
            st = res.states[ea]
            args = {}
            for r in range(4):
                v = st.regs.get(r, ("unres", "r%d not set" % r))
                args[r] = ("unres", "pointer into caller's frame") if v[0] == "sp" else v
            if g not in entry:
                entry[g] = (st.p, st.b, args, st.nv)
                work.append(g)
            else:
                p0, b0, a0, n0 = entry[g]
                p2 = normalize(PRIMASK, p0 | st.p)
                b2 = normalize(BASEPRI, b0 | st.b)
                a2 = dict((r, merge_arg(a0[r], args[r]) if r in a0 else args[r]) for r in args)
                n2 = join_nv(n0, st.nv)
                if (p2, b2, a2, n2) != entry[g]:
                    entry[g] = (p2, b2, a2, n2)
                    if g not in work:
                        work.append(g)
    for n, r in results.items():
        p, b, a, nvs = entry[n]
        r.absolute = True
        txt = "PRIMASK %s, BASEPRI %s" % (fmt_set(PRIMASK, p), fmt_set(BASEPRI, b))
        def informative(v):          # constants (or sets of them) only; skip unresolved/symbolic noise
            return all(m[0] == "c" for m in _members(v))
        known = ["r%d = %s" % (k, fmt_reg(a[k])) for k in sorted(a) if informative(a[k])]
        if known:
            txt += "; args from callers: " + ", ".join(known)
        txt += " | " + nvic_tag(State(p, b, {}, {}, nvs), True)
        r.entry_text = txt
    return results, entry


# ============================================================================
# CORE: report
# ============================================================================
def mask_line(st):
    return "PRIMASK %s, BASEPRI %s" % (fmt_set(PRIMASK, st.p), fmt_set(BASEPRI, st.b))


def eligible_irqs(st):
    """Possible external IRQ eligibility within one modeled state, not preemption."""
    if st.p == frozenset([C(1)]):
        return frozenset()
    return frozenset(i for i in range(CONFIG['irq_count'])
                     if ('on' in nv_get(st.nv, i)[0] or 'entry' in nv_get(st.nv, i)[0])
                     and can_pass(st.b, nv_get(st.nv, i)[1]))


def correlated_eligible(packed):
    return frozenset().union(*(eligible_irqs(st) for st in packed.expand()))


def raw_nvic_text(st):
    """Sparse enable/priority configuration, without mask filtering."""
    def field(en, pr):
        return '|'.join(sorted(en)) + '@' + fmt_prio(pr)
    raw = 'default=' + field(*st.nv['rest'])
    items = ['%d:%s' % (i, field(*st.nv[i])) for i in sorted(k for k in st.nv if k != 'rest')]
    if items:
        raw += ', ' + ', '.join(items)
    return raw


def state_text(res, st):
    """Keep concise single-state reports; never use projected fields to infer
    eligibility across multiple alternatives. Deduplicate displayed outcomes
    even if the underlying register/stack values differ."""
    absolute = getattr(res, 'absolute', False)
    if not isinstance(st, CorrelatedState):
        return mask_line(st) + " | " + nvic_tag(st, absolute)
    alternatives = st.expand()
    projection = st.project()
    def detail(a):
        text = mask_line(a) + " | " + nvic_tag(a, absolute)
        if absolute and len(alternatives) > 1:
            text += " (raw NVIC: " + raw_nvic_text(a) + ")"
        return text
    details = sorted(set(detail(a) for a in alternatives))
    if len(details) == 1:
        # Preserve the legacy concise format when all displayed information
        # agrees (e.g. alternatives differ solely in ordinary registers).
        a = alternatives[0]
        return mask_line(a) + " | " + nvic_tag(a, absolute) + (" [widened]" if st.widened else "")
    # Only the per-alternative computation is used to derive eligibility.
    if absolute:
        eligible = correlated_eligible(st)
        tag = "NVIC: {%s} (possible eligible IRQs across alternatives)" % ', '.join(map(str, sorted(eligible)))
    else:
        tag = "NVIC: relative alternatives"
    return mask_line(projection) + " | " + tag + " [" + " ; ".join(details) + "]"


def report_lines(res):
    f = res.func
    lines = ["func %s @ 0x%08X%s" % (f.name, f.entry, "  (ISR root)" if f.isr else "")]
    if getattr(res, "entry_text", None):
        lines.append("  entry state: %s" % res.entry_text)
    elif getattr(res, "relative", False):
        lines.append("  (no absolute state: not reached from Reset_Handler or an ISR; values are relative to entry)")
    changes = []     # (ea, text incl. join marker, asm, is_join, masks only)
    prev = None
    for ea in f.order:
        st = res.packed_states.get(ea)
        if st is None:
            continue
        text = state_text(res, st)
        is_join = ea in res.joins
        if prev is None or text != prev or is_join:
            changes.append((ea, text + ("   [join]" if is_join else ""), f.insns[ea].text,
                            is_join, mask_line(st.project())))
        prev = text
    for ea, text, asm, _j, _m in changes:
        lines.append("  0x%08X  %s    ; %s" % (ea, text, asm))
    if res.summary is not None:
        lines.append("  exit: %s" % state_text(res, res.packed_exit))
    elif getattr(res, "incomplete", False):
        lines.append("  exit: none recovered (unresolved control flow; actual return behavior unknown)")
    else:
        lines.append("  exit: none (no reachable return)")
    for ea, text in res.notes:
        lines.append("  note 0x%08X: %s" % (ea, text))
    dead = [ea for ea in res.unreachable if f.insns[ea].mn != "nop"]   # nop = alignment padding
    if getattr(res, "incomplete", False):
        lines.append("  WARNING: incomplete control-flow summary; reported states cover recovered paths only, not all possible executions")
    if dead:
        label = "not reached via recovered CFG" if getattr(res, "incomplete", False) else "unreachable"
        lines.append("  %s: %d instruction(s) from 0x%08X" % (label, len(dead), dead[0]))
    return lines, changes


def report_text(results, funcs):
    sub = subpriority_bits()
    out = ["Bounded correlated reconstruction (max alternatives=%d); call summaries and caller entries are projected independently until Phase 6. Eligibility is mask-based on recovered paths, not a full preemption verdict." % CONFIG["max_alternatives"], "ASSUMPTION: fixed AIRCR.PRIGROUP=%d (%d preemption bits, %d subpriority bits); dynamic changes not modelled." % (CONFIG["prigroup"], CONFIG["prio_bits"] - sub, sub), ""]
    if any(getattr(r, "incomplete", False) for r in results.values()):
        out.extend(["WARNING: unresolved control flow exists; reports describe recovered execution paths only. Missing paths may change interrupt eligibility.", ""])
    for name in sorted(results, key=lambda n: funcs[n].entry):
        lines, _ = report_lines(results[name])
        out.extend(lines)
        out.append("")
    return "\n".join(out)


# ============================================================================
# VECTOR TABLE (core part: works on a list of words)
# ============================================================================
def isr_handlers(words, valid=None):
    """words: the vector table as ints (word 0 = initial SP), possibly followed
    by non-table data. valid(w) says whether w is a plausible handler address
    (Thumb bit set and inside code); without it only the Thumb bit is checked.
    The table ends at the first non-zero entry (index >= 16) that is not valid
    (e.g. the BootRAM magic word or the start of code).
    Returns (handlers, default_handler, warning)."""
    def ok(w):
        return bool(w & 1) and (valid is None or valid(w))

    if len(words) < 17:
        return set(), None, "vector table too short"
    if not ok(words[1]):
        return set(), None, "word 1 (reset vector) is not a valid code address: table location looks wrong"
    irq = []
    for w in words[16:16 + CONFIG["irq_count"]]:
        if w == 0:
            continue
        if not ok(w):
            break
        irq.append(w)
    if not irq:
        return set(), None, "no IRQ entries"
    counts = {}
    for w in irq:
        counts[w] = counts.get(w, 0) + 1
    default = max(counts, key=lambda k: counts[k])
    return set(w & ~1 for w in irq if w != default), default & ~1, None


# ============================================================================
# IDA ADAPTER
# ============================================================================
def thumb_memx(raw, mn):
    if not raw or mn not in ("ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "str", "strb", "strh"):
        return None
    a = int.from_bytes(raw[:2], "little")
    if len(raw) == 2 and a & 0xF000 == 0x5000:
        return ("memx", (a >> 3) & 7, (a >> 6) & 7, 0)
    if len(raw) == 4:
        b = int.from_bytes(raw[2:], "little")
        if a & 0xFFF0 in (0xF840,0xF850,0xF800,0xF810,0xF820,0xF830,0xF910,0xF930) and b & 0x0FC0 == 0:
            return ("memx", a & 15, b & 15, (b >> 4) & 3)
    return None


# ============================================================================
# Public result snapshot and integration interface (schema version 1).
# ============================================================================
SCHEMA_VERSION = 1
TOOL_VERSION = '6G.5'


def _public_value(values):
    values = frozenset(values)
    if values and all(v[0] == 'c' for v in values):
        ns = sorted(v[1] for v in values)
        return {'kind': 'constant', 'value': ns[0]} if len(ns) == 1 else {'kind': 'set', 'values': ns}
    return {'kind': 'unknown', 'reasons': sorted({fmt_val(BASEPRI, v) for v in values if v[0] != 'c'})}


def _public_enable(en):
    if en == frozenset(['on']):
        return {'kind': 'constant', 'value': True}
    if en == frozenset(['off']):
        return {'kind': 'constant', 'value': False}
    return {'kind': 'unknown'}


def _public_irq(st, registers=False):
    def field(en, pr):
        return {'enabled': _public_enable(en), 'priority': _public_value(pr)}
    out = {'primask': _public_value(st.p), 'basepri': _public_value(st.b),
           'nvic': {'default': field(*st.nv['rest']), 'overrides': {
               str(k): field(*st.nv[k]) for k in sorted(x for x in st.nv if isinstance(x, int) and 0 <= x < CONFIG['irq_count'])}},
           'possibly_mask_permitted': sorted(eligible_irqs(st))}
    if registers:
        out['registers'] = {'r%d' % r: _public_value(_members(st.regs.get(r, VALUE_TOP))) for r in range(13)}
    return out


def _json_key(x):
    return json.dumps(x, sort_keys=True, separators=(',', ':'))


def _public_packed(packed, registers=False):
    alternatives = {_json_key(a): a for a in (_public_irq(st, registers) for st in packed.expand())}
    alts = [alternatives[k] for k in sorted(alternatives)]
    return {'alternatives': alts, 'widened': bool(packed.widened),
            'possibly_mask_permitted': sorted(set().union(*(set(a['possibly_mask_permitted']) for a in alts)))}


def _diagnostic_code(message):
    # These codes describe the existing engine's notes, not additional analysis.
    for prefix, code in (
        ('configured mask-neutral assumption', 'INTERRUPT_NEUTRAL_ASSUMPTION'),
        ('recursive dependency', 'RECURSIVE_ASSUMED_RETURN'),
        ('unresolved or external call', 'UNRESOLVED_CALL_ASSUMED_RETURN'),
        ('incomplete callee', 'INCOMPLETE_CALLEE'),
        ('unresolved control flow', 'UNRESOLVED_CONTROL_FLOW'),
        ('synchronous exception', 'SYNCHRONOUS_EXCEPTION_ASSUMPTION'),
        ('generalized context', 'GENERALIZED_CONTEXT'),
        ('unresolved store', 'UNRESOLVED_STORE'),
        ('unbounded computed store', 'UNRESOLVED_STORE'),
        ('AIRCR written', 'FIXED_PRIORITY_GROUPING'),
        ('VTOR written', 'VTOR_UNMODELED'),
        ('system handler priority', 'SYSTEM_PRIORITY_UNMODELED'),
        ('FAULTMASK', 'FAULTMASK_UNMODELED'),
        ('ASSUMPTION: exclusive store', 'STREX_ASSUMED_SUCCESS'),
        ('ASSUMPTION: unprivileged memory access', 'UNPRIVILEGED_ACCESS_ASSUMED_SUCCESS'),
        ('NVIC ', 'NVIC_WRITE_UNRESOLVED'),
    ):
        if message.startswith(prefix):
            return code
    if 'no recovered return' in message:
        return 'NO_RECOVERED_RETURN'
    if 'generalized overflow' in message:
        return 'GENERALIZED_CALLEE'
    if 'written with unresolved value' in message:
        return 'MASK_WRITE_UNRESOLVED'
    return 'ANALYSIS_NOTE'


class AnalysisResults:
    """Immutable-by-interface detached snapshot. Public queries return copies.

    Addresses are integers (including in JSON); IDs are local to this snapshot.
    A missing instruction state is not proof of unreachability. State is PRE
    instruction. IRQ eligibility is mask-only, never a preemption verdict.
    """
    def __init__(self, ev, root_labels, root_notes=(), metadata=None):
        insts = ev.completed_instances
        table = []
        interned = {}
        def intern(record):
            key = _json_key(record)
            if key not in interned:
                interned[key] = len(table)
                table.append(record)
            return interned[key]
        # Separate final-input call observations from intermediate worklist
        # observations. Historical outputs can remain in monotone joins.
        edges = []
        for ident, inst in sorted(insts.items()):
            events = getattr(inst.result, 'call_events', {})
            final_keys = {ea: {s.key(): s for s in p.expand()} for ea, p in inst.result.packed_states.items()
                          if inst.plan.func.insns[ea].is_call}
            observed = {}
            for (ea, key), (child, status) in events.items():
                if child is not None and child not in insts:
                    raise RuntimeError('call observation references incomplete instance')
                k = (ea, child, status)
                ids = observed.setdefault(k, set())
                if key in final_keys.get(ea, {}):
                    ids.add(intern(_public_packed(CorrelatedState([final_keys[ea][key]]), True)))
            for (ea, child, status), ids in sorted(observed.items(), key=lambda kv: repr(kv[0])):
                edges.append({'caller_instance_id': ident, 'call_address': ea,
                              'callee_instance_id': child, 'target_name': inst.plan.func.insns[ea].callee,
                              'status': status, 'matches_final_input': bool(ids), 'final_input_state_ids': sorted(ids)})
        final_reached = set(root_labels)
        while True:
            new = final_reached | {e['callee_instance_id'] for e in edges if e['matches_final_input'] and
                                   e['caller_instance_id'] in final_reached and e['callee_instance_id'] is not None}
            if new == final_reached:
                break
            final_reached = new
        incoming = {i: [] for i in insts}; outgoing = {i: [] for i in insts}
        for e in edges:
            outgoing[e['caller_instance_id']].append(e)
            if e['callee_instance_id'] is not None:
                incoming[e['callee_instance_id']].append(e)
        functions = []
        for name, f in sorted(ev.funcs.items(), key=lambda kv: kv[1].entry):
            plan = ev.plans.get(name)
            functions.append({'address': f.entry, 'name': name, 'isr': f.isr,
                'instance_ids': [i for i,x in sorted(insts.items()) if x.plan.func is f],
                'entry_dependencies': list(plan.entry_dependencies) if plan else None,
                'projected_out_registers': ['r%d' % r for r in sorted(set(range(13)) - plan.input_regs)] if plan else None,
                'dependency_inventory': 'conservative candidate inputs, not a proven minimal dependency slice; omitted entry registers are projected out, not recovered unknowns',
                'compact_template': bool(plan and plan.template is not None),
                'instructions': [{'address': ea, 'mnemonic': f.insns[ea].mn,
                    'text': f.insns[ea].text, 'successors': list(f.insns[ea].succs),
                    'conditional': bool(f.insns[ea].cond), 'call': bool(f.insns[ea].is_call),
                    'return': bool(f.insns[ea].is_return), 'unresolved_exit': bool(f.insns[ea].unresolved_exit),
                    **({'register_tracking_policy': _D63_LIVENESS.register_policy(name, ea)} if hasattr(_D63_LIVENESS, 'register_policy') else {})} for ea in f.order],
                **({'demanded_return_registers': sorted(_D63_LIVENESS.outputs[name]), 'not_tracked_exit_registers': sorted(set(range(13))-_D63_LIVENESS.outputs[name]), 'discardable_exit_memory_spans': sorted(_D63_LIVENESS.exit_dead[name])} if hasattr(_D63_LIVENESS, 'register_policy') else {})})
        instances = []
        diagnostics = [{'code': code, 'scope': 'global', 'message': msg} for code,msg in (
            ('RECOVERED_PATHS_ONLY', 'Results cover recovered CFG paths; known conditions are evaluated, unknown conditions retain both outcomes; no symbolic feasibility solving.'),
            ('UNRESOLVED_EFFECT_POLICY', 'Configured ignore policy assumes interrupt effects unchanged; unresolved policy invalidates tracked effects. Unknown jump edges are always excluded. Ordinary call and exception continuations may be assumed.'),
            ('FIXED_PRIORITY_GROUPING', 'Configured PRIGROUP is assumed fixed.'),
            ('STREX_ASSUMED_SUCCESS', 'Executed exclusive stores are assumed successful.'),
            ('ABI_AND_MEMORY_LIMITS', 'Privileged AAPCS execution assumed; general memory and cross-frame stack effects not modeled.' if _D6_MEMORY is None else 'Experimental sparse SRAM and stack model under synchronous AAPCS assumptions; not complete memory reconstruction.'),
            ('NO_ASYNC_ISR_MODEL', 'No asynchronous ISR effects, pending IRQs, active priority or full preemption modeled.'),
            ('WHITELIST_ASSUMPTION', 'Configured interrupt-neutral functions preserve masks and NVIC; libc constructors may violate this assumption.'),
            ('WORKLIST_PROVENANCE', 'Intermediate call observations may contribute to joined states; final-input matches are not proof of feasible execution.'),
        )]
        diagnostics.extend({'scope': 'global', 'code': 'ROOT_DISCOVERY', 'message': n} for n in root_notes)
        for ident, inst in sorted(insts.items()):
            r = inst.result
            ids = []
            for ea, message in r.notes:
                d = {'scope': 'instruction', 'instance_id': ident, 'address': ea,
                     'code': _diagnostic_code(message), 'message': message}
                if d['code'] in ('RECURSIVE_ASSUMED_RETURN', 'UNRESOLVED_CALL_ASSUMED_RETURN', 'INTERRUPT_NEUTRAL_ASSUMPTION'):
                    d['assumption'] = 'callee_returns'
                    d['affected_fields'] = ['PRIMASK','BASEPRI','NVIC']
                    d['effect_policy'] = 'ignore' if 'assumed unchanged' in message else 'unresolved'
                if d['code'] == 'SYNCHRONOUS_EXCEPTION_ASSUMPTION':
                    d['effect_policy'] = 'ignore' if 'ignored' in message or 'neutral' in message else 'unresolved'
                    d['assumption'] = 'continuation_assumed' if 'continuation assumed' in message else 'path_excluded'
                    d['affected_fields'] = ['PRIMASK','BASEPRI','NVIC']
                if d['code'] == 'UNRESOLVED_CONTROL_FLOW':
                    d['effect_policy'] = CONFIG['unresolved_jump_effects']
                    d['assumption'] = 'unknown_edge_excluded'
                    d['affected_fields'] = ['PRIMASK','BASEPRI','NVIC']
                if d['code'] in ('INCOMPLETE_CALLEE','GENERALIZED_CALLEE','NO_RECOVERED_RETURN'):
                    d['related_instance_ids'] = sorted({e['callee_instance_id'] for e in outgoing[ident] if e['call_address']==ea and e['callee_instance_id'] is not None})
                ids.append(len(diagnostics)); diagnostics.append(d)
            for flag in sorted(r.coverage_flags):
                ids.append(len(diagnostics)); diagnostics.append({'scope': 'instance', 'instance_id': ident,
                    'code': flag.upper(), 'message': 'Local or inherited coverage flag: ' + flag})
            points = []
            for ea, p in sorted(r.packed_states.items()):
                points.append({'address': ea, 'state_id': intern(_public_packed(p)), 'join': ea in r.joins,
                    **({'register_tracking_status': _D63_LIVENESS.observation_status(r.func.name, ea, p)} if hasattr(_D63_LIVENESS, 'observation_status') else {})})
            instances.append({'instance_id': ident, 'function_address': r.func.entry,
                'function_name': r.func.name, 'generalized': inst.generalized,
                'generalized_dependency': bool(r.generalized_dependency),
                'final_input_reachable': ident in final_reached,
                'root_labels': sorted(root_labels.get(ident, ())), 'callers': incoming[ident], 'calls': outgoing[ident],
                'entry_state_id': intern(_public_packed(CorrelatedState([inst.entry]), True)),
                'exit_state_id': intern(_public_packed(r.packed_exit, True)) if r.packed_exit else None,
                'return_status': 'recovered' if r.packed_exit else 'no_recovered_return' if r.incomplete else 'no_return_in_recovered_cfg',
                'instruction_states': points, 'not_reached_addresses': sorted(r.unreachable),
                'coverage_flags': sorted(r.coverage_flags), 'incomplete': bool(r.incomplete),
                'diagnostic_ids': ids})
        self._data = {'schema_version': SCHEMA_VERSION, 'tool_version': TOOL_VERSION,
            'metadata': {**(metadata or {}), 'architecture': 'ARM Cortex-M', 'address_encoding': 'integer', 'state_timing': 'before_instruction'},
            'configuration': copy.deepcopy(CONFIG), 'roots': [{'instance_id': i, 'labels': sorted(v)} for i,v in sorted(root_labels.items())],
            'functions': functions, 'instances': instances, 'states': table, 'diagnostics': diagnostics}
        self._instances = {i['instance_id']: i for i in instances}
        self._functions = {f['address']: f for f in functions}
        self._points = {i['instance_id']: {p['address']: p for p in i['instruction_states']} for i in instances}
        self._data['statistics'] = self._statistics()

    def _statistics(self):
        count = {k: {'constant': 0, 'set': 0, 'unknown': 0} for k in ('primask','basepri','nvic_enabled','nvic_priority')}
        def category(values):
            if any(v['kind'] == 'unknown' for v in values): return 'unknown'
            ns = set().union(*(set(v['values']) if v['kind'] == 'set' else {v['value']} for v in values))
            return 'constant' if len(ns) == 1 else 'set'
        points = 0; unique = set(); widened = 0
        for i in self._instances.values():
            if not i['final_input_reachable']: continue
            for p in i['instruction_states']:
                points += 1; unique.add(p['address'])
                record = self._data['states'][p['state_id']]; widened += int(record['widened'])
                alts = record['alternatives']
                for field in ('primask','basepri'):
                    count[field][category([a[field] for a in alts])] += 1
                for irq in range(self._data['configuration']['irq_count']):
                    fields = [a['nvic']['overrides'].get(str(irq), a['nvic']['default']) for a in alts]
                    for k, field in (('nvic_enabled','enabled'),('nvic_priority','priority')):
                        count[k][category([a[field] for a in fields])] += 1
        return {'functions_discovered': len(self._functions), 'functions_evaluated': sum(bool(f['instance_ids']) for f in self._functions.values()),
                'instances': len(self._instances), 'generalized_instances': sum(i['generalized'] for i in self._instances.values()),
                'final_input_instances': sum(i['final_input_reachable'] for i in self._instances.values()),
                'instruction_context_pairs': points, 'unique_instruction_addresses': len(unique), 'widened_points': widened,
                'specificity': count, 'specificity_scope': 'root-connected final-input observations; not accuracy or proof of feasibility'}

    def to_dict(self): return copy.deepcopy(self._data)
    def get_functions(self): return copy.deepcopy(self._data['functions'])
    def get_roots(self): return copy.deepcopy(self._data['roots'])
    def get_state_record(self, state_id): return self._state(state_id)
    def get_instances(self, func_addr=None):
        return copy.deepcopy([i for i in self._instances.values() if func_addr is None or i['function_address'] == func_addr])
    def _state(self, ident):
        if ident is None: return None
        if type(ident) is not int or not 0 <= ident < len(self._data['states']): raise KeyError(ident)
        return copy.deepcopy(self._data['states'][ident])
    def get_state(self, address, instance_id):
        p = self._points[instance_id].get(address)
        return self._state(p['state_id']) if p else None
    def get_states(self, address):
        return [{'instance_id': i, 'final_input_reachable': self._instances[i]['final_input_reachable'], 'state': self.get_state(address, i)} for i in self._points if address in self._points[i]]
    def get_entry(self, instance_id): return self._state(self._instances[instance_id]['entry_state_id'])
    def get_exits(self, instance_id): return self._state(self._instances[instance_id]['exit_state_id'])
    def get_callers(self, instance_id): return copy.deepcopy(self._instances[instance_id]['callers'])
    def get_callees(self, instance_id, call_addr=None):
        return copy.deepcopy([e for e in self._instances[instance_id]['calls'] if call_addr is None or e['call_address'] == call_addr])
    def get_diagnostics(self, instance_id=None):
        return copy.deepcopy(self._data['diagnostics'] if instance_id is None else [self._data['diagnostics'][i] for i in self._instances[instance_id]['diagnostic_ids']])
    def get_statistics(self): return copy.deepcopy(self._data['statistics'])
    def export_json(self, path, *, pretty=False):
        with open(path, 'w', encoding='utf-8') as f:
            json.dump(self._data, f, indent=2 if pretty else None, separators=None if pretty else (',', ':'), sort_keys=True)
            f.write('\n')
    def text_report(self, verbose=None): return _snapshot_text(self._data, verbose)


@contextmanager
def _analysis_config(config):
    # Existing core uses CONFIG globally. Restore on errors; sequential API only.
    old = copy.deepcopy(CONFIG)
    try:
        CONFIG.clear(); CONFIG.update(copy.deepcopy(config)); yield
    finally:
        CONFIG.clear(); CONFIG.update(old)


def _input_value(value, allowed, label):
    if value is None: return VALUE_TOP
    ns = value if isinstance(value, (list, tuple, set, frozenset)) else [value]
    if not ns or any(type(x) is not int or not allowed(x) for x in ns):
        raise ValueError('invalid ' + label)
    members = {C(x) for x in ns}
    if len(members) > CONFIG['max_set']: raise ValueError(label + ' exceeds value limit')
    return value_from_members(members)


def validate_configuration(config):
    bounds={'irq_count':(1,240),'prio_bits':(1,8),'prigroup':(0,7),
            'max_alternatives':(1,None),'max_set':(1,None),'max_symbolic_set':(1,None),
            'max_expr_nodes':(1,None),'max_contexts':(1,None),'max_restarts':(0,None),
            'comment_context_limit':(1,None)}
    for k,(lo,hi) in bounds.items():
        v=config[k]
        if type(v) is not int or v<lo or (hi is not None and v>hi): raise ValueError('invalid configuration: '+k)
    for k in ('unresolved_call_effects','recursive_call_effects','unresolved_jump_effects','exception_effects'):
        if config[k] not in ('ignore','unresolved'): raise ValueError('invalid configuration: '+k)
    if not isinstance(config['neutral_svc_immediates'],list) or any(type(v) is not int or not 0<=v<=255 for v in config['neutral_svc_immediates']): raise ValueError('invalid neutral SVC list')
    if config['mode'] not in ('absolute','relative'): raise ValueError('invalid mode')
    if config['comment_mode'] not in ('changes','relevant','all'): raise ValueError('invalid comment_mode')
    for k in ('mask_neutral','entry_functions'):
        if not isinstance(config[k],list) or any(not isinstance(v,str) for v in config[k]): raise ValueError('invalid configuration: '+k)
    for k in ('ida_comments','verbose_report','nvic_show_primask'):
        if type(config[k]) is not bool: raise ValueError('invalid configuration: '+k)
    v=config['vtor_fallback']
    if v is not None and (type(v) is not int or not 0<=v<=0xffffffff or v%4): raise ValueError('invalid vector table base')

class Analyzer:
    """Prepared firmware; each public request returns an independent snapshot.
    Caller-provided state is abstract; unspecified fields are unknown. No IDA
    calls are needed after preparation. Calls must be made sequentially.
    """
    def __init__(self, funcs=None, *, reset_name=None, isr_names=(), configuration=None, metadata=None):
        self.config = copy.deepcopy(CONFIG)
        if configuration is not None:
            if set(configuration) - set(CONFIG): raise ValueError('unknown configuration key')
            self.config.update(copy.deepcopy(configuration))
        validate_configuration(self.config)
        self.root_notes = []
        if funcs is None:
            with _analysis_config(self.config):
                funcs, reset_name, isr_names, self.root_notes, extracted = extract_ida_firmware()
            metadata = {**(metadata or {}), **extracted}
        self.funcs = funcs; self.reset_name = reset_name; self.isr_names = tuple(isr_names)
        self.metadata = copy.deepcopy(metadata or {})

    def analyze(self):
        with _analysis_config(self.config):
            ev, labels = evaluate_firmware(self.funcs, self.reset_name, self.isr_names)
            return AnalysisResults(ev, labels, self.root_notes, {**self.metadata, 'analysis_request': 'firmware_roots'})

    def evaluate(self, function_addr, *, registers=None, primask=None, basepri=None, nvic=None, nvic_default=None):
        """Evaluate a function entry, not an arbitrary mid-function address.
        Inputs: integer or finite list (None unknown); BASEPRI/IPR raw bytes
        with unimplemented low bits zero. NVIC fields enabled bool/None,
        priority integer/list/None. Unspecified IRQs use nvic_default or unknown.
        Returns AnalysisResults with one requested root plus its callees.
        """
        with _analysis_config(self.config):
            matches = [f.name for f in self.funcs.values() if f.entry == function_addr]
            if len(matches) != 1: raise ValueError('unknown or ambiguous function address')
            def pri(v): return _input_value(v, lambda x: 0 <= x <= 255 and x & basepri_mask() == x, 'raw priority')
            def nvfield(d, default=None):
                if not isinstance(d, dict) or set(d)-{'enabled','priority'}: raise ValueError('invalid NVIC field')
                e = d.get('enabled', None); p = d.get('priority', None)
                if e is not None and type(e) is not bool: raise ValueError('enabled must be bool or None')
                en = frozenset(['on' if e else 'off']) if e is not None else frozenset(['on','off'])
                return (en if 'enabled' in d or default is None else default[0],
                        frozenset(_members(pri(p))) if 'priority' in d or default is None else default[1])
            default = nvfield(nvic_default or {}); nv = {'rest': default}
            for n, field in (nvic or {}).items():
                if type(n) is not int or not 0 <= n < CONFIG['irq_count']: raise ValueError('invalid IRQ number')
                nv[n] = nvfield(field, default)
            regs = {}
            for r,v in (registers or {}).items():
                if not isinstance(r, str) or r not in {'r%d'%i for i in range(13)}: raise ValueError('unsupported register')
                regs[int(r[1:])] = _input_value(v, lambda x: 0 <= x <= 0xffffffff, r)
            st = State(frozenset(_members(_input_value(primask, lambda x: x in (0,1), 'PRIMASK'))),
                       frozenset(_members(pri(basepri))), regs, {}, _canon(nv))
            ev = ContextEvaluator(self.funcs, CONFIG['max_contexts'], CONFIG['max_restarts'])
            root = ev.evaluate_root(matches[0], st)
            return AnalysisResults(ev, {root.id: {'caller-supplied entry'}}, metadata={**self.metadata, 'analysis_request': 'caller_supplied_function_entry'})


def analyze_firmware(funcs=None, **kwargs):
    """Convenience API; omit funcs inside IDA to extract the current database."""
    return Analyzer(funcs, **kwargs).analyze()


def _value_text(v, hexvalue=False):
    def fmt(n): return '0x%02X' % n if hexvalue else str(n)
    if v['kind'] == 'constant': return fmt(v['value'])
    if v['kind'] == 'set': return '{' + '|'.join(fmt(n) for n in v['values']) + '}'
    return '?'


def _record_text(record, raw=True):
    if record is None: return 'none recovered'
    def field(d):
        e = d['enabled']; en = ('ON' if e['value'] else 'OFF') if e['kind'] == 'constant' else '?'
        return en + '@' + _value_text(d['priority'], True)
    lines = []
    for a in record['alternatives']:
        text = 'PRIMASK ' + _value_text(a['primask']) + ', BASEPRI ' + _value_text(a['basepri'], True)
        if raw:
            text += ' | NVIC default=' + field(a['nvic']['default'])
            text += ''.join(', %s:%s' % (k,field(v)) for k,v in sorted(a['nvic']['overrides'].items(),key=lambda kv:int(kv[0])))
        lines.append(text)
    return ' ; '.join(lines) + ' | possibly mask-permitted {' + ','.join(map(str,record['possibly_mask_permitted'])) + '}' + (' [widened]' if record['widened'] else '')


def _relevant_points(data, inst, f, verbose=False):
    by = {x['address']: x for x in f['instructions']}
    prev = None
    for p in inst['instruction_states']:
        ins = by[p['address']]; sid = p['state_id']
        # Print all memory operations conservatively (including possible
        # NVIC readback), explicit mask operations, calls, returns and joins.
        if verbose or prev != sid or p['join'] or ins['call'] or ins['return'] or ins['unresolved_exit'] or ins['mnemonic'] in ('svc','udf','bkpt','cmp','cmn','tst','teq','cbz','cbnz') or ins['mnemonic'].startswith(('ldr','str','ldm','stm','mrs','msr','cps','pop','push','strex','ldrex')):
            yield p, ins
        prev = sid


def _snapshot_text(data, verbose=None):
    if verbose is None: verbose = data['configuration']['verbose_report']
    out = ['IRQ reconstruction — Phase ' + TOOL_VERSION, 'States BEFORE instruction; raw NVIC and mask-only eligibility; recovered paths only.',
           'Instance IDs local to this report. Historical observations may contribute to joined states.',
           'Configuration: ' + _json_key(data['configuration'])]
    out.extend('  [%s] %s' % (d['code'], d['message']) for d in data['diagnostics'] if d['scope']=='global')
    instances = {i['instance_id']: i for i in data['instances']}
    states = data['states']
    for f in data['functions']:
        out.append('\nFunction %s @ 0x%08X (%d instances)' % (f['name'],f['address'],len(f['instance_ids'])))
        for ident in f['instance_ids']:
            i = instances[ident]
            out.append('  instance %d: %s%s%s' % (ident,f['name'],' [generalized]' if i['generalized'] else '', ' [historical worklist context]' if not i['final_input_reachable'] else ''))
            out.extend('    root: ' + label for label in i['root_labels'])
            for e in i['callers']:
                out.append('    caller instance %d @ 0x%08X%s' % (e['caller_instance_id'],e['call_address'],'' if e['matches_final_input'] else ' [intermediate observation]'))
            entry = states[i['entry_state_id']]
            out.append('    entry: ' + _record_text(entry))
            for a in entry['alternatives']:
                policy=next((x.get('register_tracking_policy') for x in f['instructions'] if x['address']==f['address']),None)
                dead=set(policy['not_tracked_due_to_irrelevance']) if policy else set()
                out.append('    entry registers: ' + ', '.join('%s=%s'%(k,_value_text(v,True)) for k,v in a['registers'].items() if int(k[1:]) not in dead and (k in ('r0','r1','r2','r3') or v['kind']!='unknown')))
                if policy:out.append('    entry registers not tracked (irrelevant): '+(', '.join('r%d'%r for r in sorted(dead)) or 'none'))
            calls_by_ea = {}
            for e in i['calls']: calls_by_ea.setdefault(e['call_address'], []).append(e)
            for p,ins in _relevant_points(data,i,f,verbose):
                out.append('    0x%08X%s  %s ; %s' % (p['address'],' [join]' if p['join'] else '',_record_text(states[p['state_id']]), ins['text'] or ins['mnemonic']))
                if verbose and 'register_tracking_status' in p:
                    status=p['register_tracking_status'];policy=ins['register_tracking_policy']
                    out.append('      projected out: %s; tracked but non-concrete: %s; root-relative: %s' % (','.join('r%d'%r for r in policy['not_tracked_due_to_irrelevance']) or 'none', ','.join('r%d'%r for r in status['tracked_but_not_concretely_resolved_in_some_alternative']) or 'none', ','.join('r%d'%r for r in status['root_relative_in_some_alternative']) or 'none'))
                for e in calls_by_ea.get(p['address'], ()):
                    out.append('      call: %s -> %s%s' % (e['target_name'] or 'indirect', ('instance %d'%e['callee_instance_id']) if e['callee_instance_id'] is not None else e['status'], '' if e['matches_final_input'] else ' [intermediate observation]'))
            out.append('    exit (%s): %s' % (i['return_status'], _record_text(states[i['exit_state_id']] if i['exit_state_id'] is not None else None)))
            if i['generalized_dependency']: out.append('    WARNING: depends on generalized context')
            if i['incomplete']: out.append('    WARNING: incomplete coverage or assumed continuation; not all possible executions established')
            for d in (data['diagnostics'][j] for j in i['diagnostic_ids']):
                out.append('    [%s]%s %s' % (d['code'], ' @ 0x%08X'%d['address'] if 'address' in d else '', d['message']))
            out.append('    not reached via recovered CFG: %d instruction(s)' % len(i['not_reached_addresses']))
    out.append('\nRecovery specificity (not accuracy): ' + _json_key(data['statistics']))
    return '\n'.join(out)+'\n'


def _comment_points(data, inst, f, mode):
    """Select display points only; all records remain PRE instruction.

    Compare IRQ-only snapshot IDs along recovered CFG adjacency, not sorted
    instruction addresses. A different successor record is not proof of an
    executed edge or a particular instruction's post-state (joins, predicates,
    and historical observations can affect it).
    """
    if mode in ('relevant', 'all'):
        yield from _relevant_points(data, inst, f, mode == 'all')
        return
    if mode != 'changes':
        raise ValueError('invalid comment_mode')
    by = {x['address']: x for x in f['instructions']}
    points = {p['address']: p for p in inst['instruction_states']}
    selected = {f['address']}
    selected.update(data['diagnostics'][j]['address'] for j in inst['diagnostic_ids']
                    if data['diagnostics'][j]['scope'] == 'instruction')
    # Count structural predecessors, including ones not reached in this
    # context; the public snapshot does not expose per-edge feasibility.
    predecessors = {}
    for ins in by.values():
        for dest in ins['successors']:
            predecessors.setdefault(dest, set()).add(ins['address'])
    for ea, p in points.items():
        ins = by[ea]
        if ins['unresolved_exit']:
            selected.add(ea)
        for dest in ins['successors']:
            if dest not in points or points[dest]['state_id'] == p['state_id']:
                continue
            selected.add(dest)
            # Also retain the potential effect instruction in a simple edge,
            # so the pre-state is visible next to the operation. Do not
            # attribute differences at multi-predecessor joins to a store/call.
            if len(predecessors[dest]) == 1 and (ins['call'] or
                    ins['mnemonic'].startswith(('cps','msr','str','stm','strex'))):
                selected.add(ea)
    for p in inst['instruction_states']:
        if p['address'] in selected:
            yield p, by[p['address']]


def apply_ida_comments(results, idc):
    """Own only a marked suffix; preserve unrelated comments. Bounded context
    references at selected addresses; no merged IRQ verdict. Return failures.
    """
    data = results._data; cfg = data['configuration']; by = {}
    fs = {f['address']:f for f in data['functions']}
    for i in data['instances']:
        if not i['final_input_reachable']: continue
        for p,ins in _comment_points(data,i,fs[i['function_address']],cfg.get('comment_mode','relevant')):
            by.setdefault(p['address'],set())
    # At a selected address include ALL root-connected contexts reaching it.
    for i in data['instances']:
        if not i['final_input_reachable']: continue
        for p in i['instruction_states']:
            if p['address'] in by: by[p['address']].add((i['instance_id'],p['state_id']))
    failures=[]
    for ea in sorted({ins['address'] for f in data['functions'] for ins in f['instructions']}):
        try:
            old = idc.get_cmt(ea,0) or ''
            # Prior versions appended a legacy [IRQ] suffix. New comments use
            # a dedicated trailing block, preserving all other text.
            base = re.sub(r'\n?\[IRQ_STATE\][\s\S]*?\[/IRQ_STATE\]$', '', old)
            if '[IRQ]' in base: base = base.split('[IRQ]',1)[0].rstrip()  # reserved legacy suffix
            new = base
            contexts = sorted(by.get(ea,()))
            if cfg['ida_comments'] and contexts:
                limit = max(0, int(cfg['comment_context_limit']))
                lines = ['[IRQ_STATE] %d context(s); BEFORE instruction; see _irqstate report' % len(contexts)]
                for ident,sid in contexts[:limit]:
                    r = data['states'][sid]
                    flags = results._instances[ident]
                    text = _record_text(r,raw=True)
                    if len(text)>180: text = _record_text(r,raw=False)
                    if len(text)>180: text = text[:177]+'...'
                    lines.append('#%d%s: %s' % (ident,' [limited]' if flags['incomplete'] or flags['generalized'] or flags['generalized_dependency'] else '',text))
                if len(contexts)>limit: lines.append('%d more context(s) in report' % (len(contexts)-limit))
                lines.append('[/IRQ_STATE]')
                new = (base+'\n' if base else '')+'\n'.join(lines)
            if new != old and idc.set_cmt(ea,new,0) is False: failures.append(ea)
        except Exception:
            failures.append(ea)
    return failures


def extract_ida_firmware():
    import idaapi
    import idc
    import idautils
    import ida_ua
    import ida_funcs
    import ida_idp
    import ida_bytes
    import ida_segment
    import ida_lines

    reg_names = {}
    for r in range(0, 128):
        try:
            n = ida_idp.get_reg_name(r, 4)
        except Exception:
            n = None
        if n:
            reg_names[r] = n.upper()

    def gpr(name):
        m = re.match(r"^R(\d+)$", name)
        if m:
            return int(m.group(1))
        return {"SP": 13, "LR": 14, "PC": 15}.get(name)

    def norm_operand(insn, ea, i, base):
        op = insn.ops[i]
        t = op.type
        if t == ida_ua.o_reg:
            name = reg_names.get(op.reg, "?")
            if name in SPECIAL_NAMES:
                return ("special", name)
            g = gpr(name)
            wb = (idc.print_operand(ea, i) or "").rstrip().endswith("!")
            return ("regwb" if wb else "reg", g) if g is not None else ("other", name)
        if t == ida_ua.o_imm:
            return ("imm", op.value & 0xFFFFFFFF)
        if t == ida_ua.o_mem:
            if base == "ldr" and ida_segment.getseg(op.addr) is not None:
                d = ida_bytes.get_dword(op.addr)
                if d is not None:
                    return ("lit", d)
            return ("other", "mem")
        if t == ida_ua.o_displ:
            txt = ida_lines.tag_remove(idc.print_operand(ea, i) or "")
            g = gpr(reg_names.get(op.phrase, "?"))
            if g is not None:
                d = _s32(op.addr)
                if txt.endswith("!"):
                    return ("memwb", g, d, "pre")
                if re.search(r"\]\s*,", txt):
                    return ("memwb", g, d, "post")
                if txt.endswith("]"):
                    return ("mem", g, d)
                return ("memwb", g, 0, "unknown")
            return ("other", "mem")
        if t == ida_ua.o_phrase:
            txt = ida_lines.tag_remove(idc.print_operand(ea, i) or "")
            mm = re.match(r"^\[(\w+),\s*(\w+)(?:,\s*LSL\s*#(\d+))?\]$", txt, re.I)
            if mm:
                gb, gi = gpr(reg_names.get(op.phrase, "?")), gpr(mm.group(2).upper())
                if gb is not None and gi is not None:
                    return ("memx", gb, gi, int(mm.group(3) or 0))
            decoded = thumb_memx(ida_bytes.get_bytes(ea, insn.size), base)
            if decoded is not None:
                return decoded
            return ("other", "mem")
        if t in (ida_ua.o_near, ida_ua.o_far):
            return ("target", op.addr)
        if t == ida_ua.o_idpspec0:
            txt = ida_lines.tag_remove(idc.print_operand(ea, i) or "")
            mm = re.search(r",\s*(LSL|LSR|ASR)\s*#(0x[0-9a-f]+|\d+)$", txt, re.I)
            g = gpr(reg_names.get(op.reg, "?"))
            if mm and g is not None:
                return ("shifted", g, mm[1].lower(), int(mm[2], 0))
        if t == ida_ua.o_idpspec5:      # cps flag letter (value = ASCII code)
            return ("cpsflags", chr(op.value).lower())
        if t == ida_ua.o_idpspec1:      # register list: specval = bitmask
            return ("reglist", [k for k in range(16) if (op.specval >> k) & 1])
        return ("other", "op%d" % i)

    def build_func(start):
        f = ida_funcs.get_func(start)
        name = idc.get_func_name(start)
        fn = Func(name, start)
        items = [ea for ea in idautils.FuncItems(start)
                 if ida_bytes.is_code(ida_bytes.get_flags(ea))]
        itset = set(items)
        it_left = 0
        for ea in items:
            insn = ida_ua.insn_t()
            if ida_ua.decode_insn(insn, ea) == 0:
                continue
            mn, cond, it_left = normalize_mnemonic(idc.print_insn_mnem(ea), it_left)
            n = 0
            while n < 8 and insn.ops[n].type != ida_ua.o_void:
                n += 1
            raw = [norm_operand(insn, ea, i, mn) for i in range(n)]
            # merge cps flag operands into one
            flags = "".join(o[1] for o in raw if o[0] == "cpsflags")
            ops = [o for o in raw if o[0] != "cpsflags"]
            if flags:
                ops.insert(0, ("cpsflags", flags))
            text = ida_lines.tag_remove(idc.generate_disasm_line(ea, 0) or "").split(";")[0].rstrip()
            ins = Insn(ea, mn, ops, insn.size, text)
            ins.cond = cond
            nxt = ea + insn.size
            refs = list(idautils.CodeRefsFrom(ea, True))
            targets = [r for r in refs if r != nxt]
            names = {}
            for r in targets + [o[1] for o in ops if o[0] == "target"]:
                cf = ida_funcs.get_func(r)
                if cf is not None and cf.start_ea == r:
                    names[r] = idc.get_func_name(r)
            if not classify_flow(ins, nxt, itset, targets, names):
                ins.succs = [r for r in refs if r in itset]
                if not refs:
                    mark_unresolved_exit(ins, "indirect jump or unrecognised terminator '%s': flow stops here" % mn)
                elif any(r not in itset for r in refs):
                    mark_unresolved_exit(ins, "unresolved external control flow: flow stops here on external edge")
            fn.add(ins)
        return fn

    # ---- functions ------------------------------------------------------------
    funcs = {}
    by_entry = {}
    for start in idautils.Functions():
        fn = build_func(start)
        if fn.insns:
            funcs[fn.name] = fn
            by_entry[start] = fn

    # ---- vector table ---------------------------------------------------------
    base = CONFIG["vtor_fallback"]
    if base is None:
        # no VTOR scan yet: the table is normally at the start of the image
        starts = [ida_segment.getseg(x).start_ea for x in idautils.Segments()]
        base = min(starts) if starts else None
    words = []
    if base is not None:
        for k in range(16 + CONFIG["irq_count"]):
            w = ida_bytes.get_dword(base + 4 * k)
            if w is None:
                break
            words.append(w)
    def is_code_addr(w):
        seg = ida_segment.getseg(w & ~1)
        return seg is not None and bool(seg.perm & ida_segment.SEGPERM_EXEC)

    reset_name, handlers, root_notes = vector_roots(words, by_entry, is_code_addr)
    metadata = {"vector_table_address": base}
    for key, method in (("database_path", "get_idb_path"), ("input_path", "get_input_file_path"),
                        ("input_sha256", "retrieve_input_file_sha256")):
        try:
            val = getattr(idc, method)()
            if isinstance(val, bytes):
                val = val.hex()
            if val:
                metadata[key] = val
        except (AttributeError, TypeError, RuntimeError):
            pass
    return funcs, reset_name, handlers, root_notes, metadata


def run_in_ida():
    import idc
    results = analyze_firmware()
    text = results.text_report()
    path = os.path.splitext(idc.get_idb_path())[0] + "_irqstate"
    results.export_json(path + ".json")
    with open(path + ".txt", "w", encoding="utf-8") as fh:
        fh.write(text)
    failures = apply_ida_comments(results, idc)
    print("irq_mask: reports written to %s (.json and .txt)" % path)
    if failures:
        print("irq_mask: %d IDA comment update(s) failed" % len(failures))
    print("irq_mask: finished. %d evaluated instance(s)" % len(results.get_instances()))
    return results


# ============================================================================
# LOADER ENTRY POINT (ECE_4147_loader.py calls PLUGIN_ENTRY, then init/run/term)
# ============================================================================
class IrqMaskPlugin(_PLUGIN_BASE):
    flags = 0
    comment = "Recover PRIMASK/BASEPRI per instruction in Cortex-M firmware"
    help = "Context-specific static IRQ reconstruction; see irq_analysis_core.py header"
    wanted_name = "IRQ Mask Recovery"
    wanted_hotkey = "Alt-F3"

    def init(self):
        return _PLUGIN_KEEP

    def run(self, arg):
        run_in_ida()

    def term(self):
        pass


def PLUGIN_ENTRY():
    return IrqMaskPlugin()


if __name__ == "__main__":      # File > Script file... (the loader does not set __main__)
    if idaapi is not None:
        run_in_ida()
    else:
        print("irq_mask.py: run this inside IDA Pro.")