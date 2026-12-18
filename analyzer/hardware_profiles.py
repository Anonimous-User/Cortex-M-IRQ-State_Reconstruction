"""Device map profiles for the frozen evaluator. No transfer/IRQ algorithm changes.
Native profile retains the original graph's wider address classification exactly.
Other profiles track only the main, directly addressed SRAM interval. Aliases
not proved canonical are conservative barriers (not additional retained facts).
"""
from dataclasses import dataclass
@dataclass(frozen=True)
class Map:
    name: str
    ram: tuple
    graph_ram: tuple
    flash: tuple
    irq_count: int
    vector: int
    bitband_sram: bool = True
    bitband_peripheral: bool = True
    note: str = ''
    prio_bits: int = 4
    def contains(self, span, a, s):
        return type(a) is int and type(s) is int and s>0 and span[0]<=a and a+s<=span[1]
    def sram(self,a,s):return self.contains(self.ram,a,s)
    def graph_sram(self,a,s):return self.contains(self.graph_ram,a,s)
    def flash_span(self,a,s):return self.contains(self.flash,a,s)
    def valid_sp(self,sp):return self.ram[0]<sp<=self.ram[1] and sp%8==0
    def graph_sp(self,sp):return self.graph_ram[0]<sp<=self.graph_ram[1] and sp%8==0
    def sram_alias(self,a,s):return self.bitband_sram and self.contains((0x22000000,0x24000000),a,s)

NATIVE=Map('STM32F103RB',(0x20000000,0x20005000),(0x20000000,0x20100000),(0x08000000,0x08100000),43,0x08000000,note='Original frozen map and graph classification retained.')
PROFILES={p.name:p for p in (
    NATIVE,
    Map('STM32F446RE',(0x20000000,0x20020000),(0x20000000,0x20020000),(0x08000000,0x08080000),97,0x08000000,note='128 KiB main SRAM; backup SRAM not tracked.'),
    Map('MAX32600',(0x20000000,0x20008000),(0x20000000,0x20008000),(0,0x00040000),47,0,note='47 external vector positions (IRQ 0..46), 3 priority bits. RAM vector relocation and indirect reset jump not resolved by frozen root/CFG policy.',prio_bits=3),
    Map('STM32F103RB_SINE',(0x20000000,0x20005000),(0x20000000,0x20100000),(0x08000000,0x08100000),43,0x08001000,note='Native map with application vector table offset; assumes architectural reset at application entry, not inherited bootloader state. Device variant provisional.'),
    Map('STM32F469',(0x20000000,0x20050000),(0x20000000,0x20050000),(0x08000000,0x08200000),93,0x08000000,note='Main SRAM only; CCM not tracked; out-of-map stores conservative.'),
    Map('STM32F401RE',(0x20000000,0x20018000),(0x20000000,0x20018000),(0x08000000,0x08080000),85,0x08000000,note='Main SRAM only.'),
    Map('STM32L152RE',(0x20000000,0x20014000),(0x20000000,0x20014000),(0x08000000,0x08080000),57,0x08000000,note='Main SRAM; EEPROM and other unmodeled regions conservative.'),
    Map('STM32F103RE',(0x20000000,0x20010000),(0x20000000,0x20010000),(0x08000000,0x08080000),60,0x08000000),
    Map('STM32F429ZI',(0x20000000,0x20030000),(0x20000000,0x20030000),(0x08000000,0x08200000),91,0x08000000,note='Main SRAM only; CCM and backup RAM not tracked; out-of-map stores conservative.'),
    Map('SAM3X8E',(0x20070000,0x20088000),(0x20070000,0x20088000),(0x00080000,0x00100000),45,0x00080000,False,True,'Contiguous linker SRAM window; other SRAM mirror addresses and SRAM bit-band writes conservatively clear retained memory. No alias-value reconstruction.'),
    Map('MK64FN1M0',(0x1fff0000,0x20030000),(0x1fff0000,0x20030000),(0,0x00100000),86,0,False,False,'Lower and upper SRAM included. Bit-band effects not assumed exact; conservative fallback.'),
)}
TARGETS={**{n:NATIVE.name for n in ('Robot','Drone','Reflow_Oven','Soldering_Iron','Gateway')},'CNC':'STM32F429ZI','PLC':'STM32F429ZI','Heat_Press':'SAM3X8E','Steering_Control':'SAM3X8E','Console':'MK64FN1M0','uEmu.3Dprinter':'STM32F103RE'}
TARGETS.update({'Soldering-Station':'STM32F103RB','XML_Parser':'STM32L152RE','uEmu.GPSTracker':'SAM3X8E'})
TARGETS.update({'stm32_sine':'STM32F103RB_SINE','nxp_lwip_http':'MK64FN1M0','stm32_udp_echo_server':'STM32F469','stm32_tcp_echo_server':'STM32F469','st-plc':'STM32F401RE'})
TARGETS.update({'MIDI-Synthesizer':'STM32F429ZI','GPS-Receiver':'STM32F103RB','Stepper-Motor':'STM32F446RE','Pretender.max32_rf_door_lock':'MAX32600','Pretender.max32_thermostat':'MAX32600'})
ACTIVE=NATIVE

def configure(name):
    global ACTIVE
    ACTIVE=PROFILES[name]
    return ACTIVE
