import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.WellKnownPort
import GooseAsm.Flags

/-!
# `well_known_port`: a comparison as a `bool`, of a 16-bit argument

`text/well_known_port/well_known_port.goose` holds `port < 1024` on a `u16`, the
test for IANA's system ports. Two tools read that same file:

- goose-goose's assembly backend (B2.1) compiled it to
  `text/well_known_port/well_known_port.asm`: `xor eax, eax`, `cmp edi, 1024`,
  `setb al`, `ret`, the comparison kept as a value with `setcc` after its
  register is zeroed;
- hiss translated it to `GooseAsm/Spec/WellKnownPort.lean`, the specification.

`well_known_port_meets_code` proves the emitted code meets the SysV contract
whose result is hiss's `well_known_port`. The code compares the whole of `edi`
with 1024, so it relies on the narrow-args convention: the caller extends the
`u16` to 32 bits, with zeros, as both C compilers do at every call site. The
contract assumes exactly that, and no more: nothing above bit 31.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.WellKnownPort

-- The code: the file that text/well_known_port/MANIFEST lists, exactly as
-- goose-goose emitted it, read when this module is built by Graken's NASM code
-- reader and, on each instruction's AT&T spelling, Kraken's parser, which must
-- agree; pinned by its SHA-256 and checked against the allowed instruction forms.
asm_text_nasm text from "../text/well_known_port/MANIFEST" sha256 "199347634820696c779b494670762802020a22c0cbff3dc2d7c9b683d464d5a5" allowed "../text/allowed-instructions.tsv"

/-- The code the proof steps through: the emitted file, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.well_known_port

/-- The ghost value of a call: the `u16` argument. -/
structure Args where
  port : UInt16

variable [XHost]

/-- **`well_known_port`'s contract**: it touches no memory, and returns hiss's
`well_known_port` in the low 8 bits of `rax`, as C returns a `bool`: 0 or 1,
nothing promised above. The narrow-args convention: `edi` holds the argument
zero-extended to 32 bits; nothing is assumed of the upper half of `rdi`. -/
def wkpC : Contract Args where
  pre _ _ := emp
  args x t := t.regs.rdi.toBitVec.setWidth 32 = x.port.toBitVec.setWidth 32
  post _ _ _ := emp
  res x _ s := s.regs.rax.toBitVec.setWidth 8 = (Spec.WellKnownPort.well_known_port x.port).toUInt8.toBitVec

omit [XHost] in
theorem wkpC_pre (x : Args) (t : MachineData) : wkpC.pre x t = emp := rfl

omit [XHost] in
theorem wkpC_post (x : Args) (t s : MachineData) : wkpC.post x t s = emp := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_well_known_port_1"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        wkpC.args x s ∧ wkpC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (wkpC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem wkp_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.setWidth 8 = (Spec.WellKnownPort.well_known_port x.port).toUInt8.toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    wkpC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [wkpC_post, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
/-- hiss's `well_known_port` as the unsigned comparison of the port's bits. -/
theorem well_known_port_ult (p : UInt16) :
    Spec.WellKnownPort.well_known_port p = p.toBitVec.ult 1024#16 := by
  simp [Spec.WellKnownPort.well_known_port, Flags.UInt16.decide_lt]

/-- The run from the entry: X86WP steps through the four instructions. `xor`
zeroes `rax`, `cmp` leaves the flags of `edi - 1024`, which `b` reads as
`edi <ᵤ 1024`, and `setb` writes that 0 or 1 into `al`. With `edi` the port
zero-extended, comparing it with 1024 in 32 bits is comparing the port with
1024 in 16: the one place the convention is used. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (wkpC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hp, _, hrs⟩ := hpre
  xrun hk
  xend
  refine wkp_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
  · -- `al` is the comparison: `setb`'s byte, read back from the zeroed `rax`, and
    -- the 32-bit comparison of the zero-extended port is the 16-bit one.
    have hp : s.regs.rdi.toBitVec.setWidth 32 = x.port.toBitVec.setWidth 32 := hp
    rw [well_known_port_ult, Flags.toBitVec_toUInt8]
    simp only [X86WP.setWidth_replaceLow _ _ (by decide : 8 ≤ 64), hp,
      Flags.ult_setWidth_ofNat (by decide : 16 ≤ 32) _ (by decide : 1024 < 2 ^ 16)]
  · rw [hsp, wkpC_pre] at hm; xsep hm

/-- **The emitted `well_known_port` meets its contract** on every host that holds
its code, at every placement `k`. -/
theorem well_known_port_meets_code {k : Nat} (hk : XInfixAt code k) :
    wkpC.Meets 0 (Kraken.Labels.label! "gg_well_known_port_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end GooseAsm.WellKnownPort
