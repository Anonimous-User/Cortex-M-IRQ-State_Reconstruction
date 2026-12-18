"""Experimental ARM Thumb footprints, separated from singleton value semantics.
No exceptions, asynchronous effects or architectural memory remapping modeled.
Only recognized, validated operand shapes receive a narrow footprint.
"""
import dependency_primitives as P
import irq_analysis_core as M
FLAGS='flags'; MEM='mem'
CARRY={'adc','adcs','sbc','sbcs'}
BIN={'rsb','rsbs','mul','muls'}|CARRY
UN={'neg','negs','mvn','mvns'}
LONG={'umull','smull','umlal','smlal'}
DIV={'udiv','sdiv'}
MAC={'mla','mls'}
BITS={'ubfx','sbfx'}
OPS=BIN|UN|LONG|DIV|MAC|BITS|{'adr'}
FLAGGED={'adcs','sbcs','rsbs','muls','negs','mvns'}

def base(i):
    m=i.mn
    if m in OPS:return m
    if i.cond:
        for c in M.CONDS:
            if m.endswith(c) and m[:-2] in OPS:return m[:-2]
    return None

def reg(o,sp=False):
    return len(o)==2 and o[0]=='reg' and type(o[1])==int and 0<=o[1]<15 and (sp or o[1]!=13)

def imm(o):return len(o)==2 and o[0]=='imm' and type(o[1])==int

def val(o):
    return reg(o) or imm(o) or (len(o)==4 and o[0]=='shifted' and reg(('reg',o[1])) and o[2] in ('lsl','lsr','asr','ror') and type(o[3])==int and 0<=o[3]<=32)

def addr(o):
    if o[0]=='mem':return len(o)==3 and reg(('reg',o[1]),True) and type(o[2])==int
    if o[0]=='memwb':return len(o)==4 and reg(('reg',o[1]),True) and type(o[2])==int and o[3] in ('pre','post')
    return False

def footprint(i):
    if i.is_call or i.is_return or i.unresolved_exit:return None
    m=base(i);o=i.ops
    if m is not None:
        if not o or not reg(o[0]):return None
        dest={o[0][1]};read=set();args=[]
        if m in LONG:
            if len(o)!=4 or not all(reg(x) for x in o) or o[0]==o[1]:return None
            dest.add(o[1][1]);args=o if m.endswith('lal') else o[2:]
        elif m in MAC:
            if len(o)!=4 or not all(reg(x) for x in o):return None
            args=o[1:]
        elif m in DIV:
            if len(o)!=3 or not all(reg(x) for x in o):return None
            args=o[1:]
        elif m in BITS:
            if len(o)!=4 or not reg(o[1]) or not all(imm(x) for x in o[2:]) or not (0<=o[2][1]<32 and 1<=o[3][1]<=32-o[2][1]):return None
            args=o[1:2]
        elif m=='adr':
            if len(o)!=2 or not imm(o[1]):return None
            read.add(15) # PC-relative, leave computed value unknown pending decoder validation
        elif m in UN:
            if len(o)!=2 or not val(o[1]):return None
            args=o[1:]
        elif m in BIN:
            if len(o) not in (2,3) or not all(val(x) for x in o[1:]):return None
            args=o if len(o)==2 else o[1:]
        read.update(x[1] for x in args if x[0] in ('reg','shifted'))
        if m in CARRY|FLAGGED:read.add(FLAGS)
        if m in FLAGGED:dest.add(FLAGS)
        if i.cond:read.add(FLAGS)
        return 'arith',read,dest
    m=i.mn
    if m in ('ldrd','strd'):
        if len(o)!=3 or not all(reg(x) for x in o[:2]) or not addr(o[2]):return None
        if m=='ldrd' and o[0]==o[1]:return None
        b=o[2][1];d={x[1] for x in o[:2]};wb={b} if o[2][0]=='memwb' else set()
        if wb & d:return None
        if m=='ldrd':return 'read_only',{b,MEM},d|wb
        return 'memory_write',{b,MEM}|d,wb|{MEM}
    if m in ('ldm','stm','ldmia','stmia','ldmdb','stmdb'):
        if len(o)!=2 or len(o[0])!=2 or o[0][0] not in ('reg','regwb') or not reg(('reg',o[0][1]),True) or len(o[1])!=2 or o[1][0]!='reglist':return None
        b=o[0][1];d=set(o[1][1]);wb={b} if o[0][0]=='regwb' else set()
        if not d or any(not reg(('reg',r)) for r in d) or wb&d:return None
        if m.startswith('ldm'):return 'read_only',{b,MEM},d|wb
        return 'memory_write',{b,MEM}|d,wb|{MEM}
    return None

def evaluate(i,r,read):
    """Return exact 32-bit result or unknown. Carry/ADR are deliberately unknown.
    Division by zero remains unknown (trap policy not reconstructed).
    """
    m=base(i);o=i.ops
    if m is None or m in CARRY or m=='adr':return None
    if m in LONG:
        a,b=map(lambda x:P.operand(x,read),o[2:]);
        if not all(type(x)==int for x in (a,b)):return None
        if m.startswith('s'):a,b=M._s32(a),M._s32(b)
        v=a*b
        if m.endswith('lal'):
            lo,hi=map(lambda x:P.operand(x,read),o[:2]);
            if not all(type(x)==int for x in (lo,hi)):return None
            v+=lo+(hi<<32)
        return (v>>(32 if r==o[1][1] else 0))&P.MASK
    if m in BITS:
        v=P.operand(o[1],read);lsb,w=o[2][1],o[3][1]
        if type(v)!=int:return None
        v=(v>>lsb)&((1<<w)-1)
        if m=='sbfx' and v&(1<<(w-1)):v-=1<<w
        return v&P.MASK
    if m in UN:
        v=P.operand(o[1],read)
        if type(v)!=int:return None
        return ((~v) if m.startswith('mvn') else -v)&P.MASK
    args=o[1:] if len(o)>2 else o
    v=[P.operand(x,read) for x in args]
    if not all(type(x)==int for x in v):return None
    a,b=v[:2]
    if m in DIV:
        if not b:return None
        if m=='sdiv':
            a,b=M._s32(a),M._s32(b);return ((abs(a)//abs(b))*(-1 if (a<0)!=(b<0) else 1))&P.MASK
        return a//b
    if m in MAC:return (a*b+v[2] if m=='mla' else v[2]-a*b)&P.MASK
    if m.startswith('rsb'):return (b-a)&P.MASK
    if m.startswith('mul'):return (a*b)&P.MASK
    return None
