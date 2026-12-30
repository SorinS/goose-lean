import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.AbsdiffU32
import GooseAsm.Flags

/-!
# `absdiff_u32`: both arms computed, one chosen

`text/absdiff_u32/absdiff_u32.goose` returns `|a - b|` of two `u32`s, `b - a`
if `a < b` and `a - b` otherwise. Two tools read that same file:

- goose-goose's assembly backend (B2.1) compiled it to
  `text/absdiff_u32/absdiff_u32.asm`: both differences computed, in `edx` and
  `eax`, then `cmp` and `cmovb` keep the one the test chooses;
- hiss translated it to `GooseAsm/Spec/AbsdiffU32.lean`, the specification.

`absdiff_u32_meets_code` proves the emitted code meets the SysV contract whose
result is hiss's `absdiff_u32`, assuming only the low halves of the argument
registers, as SysV allows: every instruction reads and writes 32-bit registers.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.AbsdiffU32

-- The code: the file that text/absdiff_u32/MANIFEST lists, exactly as
-- goose-goose emitted it, read when this module is built by Graken's NASM code
-- reader and, on each instruction's AT&T spelling, Kraken's parser, which must
-- agree; pinned by its SHA-256 and checked against the allowed instruction forms.
asm_text_nasm text from "../text/absdiff_u32/MANIFEST" sha256 "bcf62130cb928b0faeaf61bcf01446c72a2402bdf29721191145ed426a4cfd02" allowed "../text/allowed-instructions.tsv"

/-- The code the proof steps through: the emitted file, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.absdiff_u32

/-- The ghost values of a call: the two `u32` arguments. -/
structure Args where
  a : UInt32
  b : UInt32

variable [XHost]

/-- **`absdiff_u32`'s contract**: it touches no memory, and returns hiss's
`absdiff_u32` in `rax`, zero-extended. SysV leaves the upper halves of 32-bit
arguments unspecified, so only the low 32 bits of `rdi` and `rsi` are assumed. -/
def absC : Contract Args where
  pre _ _ := emp
  args x t := t.regs.rdi.toBitVec.setWidth 32 = x.a.toBitVec ∧ t.regs.rsi.toBitVec.setWidth 32 = x.b.toBitVec
  post _ _ _ := emp
  res x _ s := s.regs.rax.toBitVec = (Spec.AbsdiffU32.absdiff_u32 x.a x.b).toBitVec.setWidth 64

omit [XHost] in
theorem absC_pre (x : Args) (t : MachineData) : absC.pre x t = emp := rfl

omit [XHost] in
theorem absC_post (x : Args) (t s : MachineData) : absC.post x t s = emp := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_absdiff_u32_1"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        absC.args x s ∧ absC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (absC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem abs_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = (Spec.AbsdiffU32.absdiff_u32 x.a x.b).toBitVec.setWidth 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    absC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [absC_post, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
/-- hiss's `absdiff_u32` on the bits: its early return is an `if`, its
comparison the unsigned comparison of the bits. -/
theorem absdiff_u32_toBitVec (a b : UInt32) :
    (Spec.AbsdiffU32.absdiff_u32 a b).toBitVec =
      if a.toBitVec.ult b.toBitVec then b.toBitVec - a.toBitVec else a.toBitVec - b.toBitVec := by
  simp only [Spec.AbsdiffU32.absdiff_u32, Flags.UInt32.lt_iff_ult]
  split <;> rfl

/-- The run from the entry: X86WP steps through the seven instructions. `edx`
gets `b - a` and `eax` gets `a - b`, `cmp edi, esi` leaves the flags of `a - b`,
which `b` reads as `a <ᵤ b`, and `cmovb eax, edx` moves `b - a` into `eax` where
that holds. Each writes a 32-bit register, zero-extended, from the low halves
of `rdi` and `rsi` alone: the bits the contract assumes. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (absC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨ha, hb⟩, _, hrs⟩ := hpre
  xrun hk
  xend
  refine abs_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
  · -- `rax` is the select of the two differences on the unsigned comparison of
    -- the low halves: hiss's `absdiff_u32` of them, as bit-vector operations.
    simp only [ha, hb]
    rw [absdiff_u32_toBitVec]
  · rw [hsp, absC_pre] at hm; xsep hm

/-- **The emitted `absdiff_u32` meets its contract** on every host that holds its
code, at every placement `k`. -/
theorem absdiff_u32_meets_code {k : Nat} (hk : XInfixAt code k) :
    absC.Meets 0 (Kraken.Labels.label! "gg_absdiff_u32_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end GooseAsm.AbsdiffU32
