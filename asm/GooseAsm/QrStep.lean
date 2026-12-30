import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.QrStep

/-!
# `qr_step`: the first routine goose-goose emitted

`text/qr_step/qr_step.goose` holds one step of ChaCha20's quarter round
(RFC 8439 §2.1: `a += b; d ^= a; d <<<= 16`) as a Goose function on `u32`.
Two tools read that same file:

- goose-goose's assembly backend compiled it to `text/qr_step/qr_step.asm`,
  NASM text (`-o out.c -s dir`, which named the file `gg_qr_step_1.asm`);
- hiss translated it to `GooseAsm/Spec/QrStep.lean`, the specification.

`qr_step_meets_code` proves the emitted code meets the SysV contract whose
result is hiss's `qr_step`. The proof follows `Add3.lean`. Code emitted
afresh for the same source changes the MANIFEST hash in the `asm_text_nasm`
line and, if it computes the result another way, the rewrites of the result
step in `r_entry`.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.QrStep

-- The code: the file that text/qr_step/MANIFEST lists, exactly as goose-goose
-- emitted it, read when this module is built by Graken's NASM code reader and, on
-- each instruction's AT&T spelling, Kraken's parser, which must agree; pinned
-- by its SHA-256 and checked against the allowed instruction forms.
asm_text_nasm text from "../text/qr_step/MANIFEST" sha256 "5396a63458d0fbdfcc6f652f5dd3c687589a73659b5bc505069429a3aa62761e" allowed "../text/allowed-instructions.tsv"

/-- The code the proof steps through: the emitted file, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.qr_step

/-- The ghost values of a call: the three `u32` arguments. -/
structure Args where
  a : UInt32
  b : UInt32
  d : UInt32

variable [XHost]

/-- **`qr_step`'s contract**: it touches no memory, and returns hiss's `qr_step`
in `rax`, zero-extended. SysV leaves the upper halves of 32-bit arguments
unspecified, so only the low 32 bits of `rdi`, `rsi` and `rdx` are assumed. -/
def qrC : Contract Args where
  pre _ _ := emp
  args x t := t.regs.rdi.toBitVec.setWidth 32 = x.a.toBitVec ∧
    t.regs.rsi.toBitVec.setWidth 32 = x.b.toBitVec ∧ t.regs.rdx.toBitVec.setWidth 32 = x.d.toBitVec
  post _ _ _ := emp
  res x _ s := s.regs.rax.toBitVec = (Spec.QrStep.qr_step x.a x.b x.d).toBitVec.setWidth 64

omit [XHost] in
theorem qrC_pre (x : Args) (t : MachineData) : qrC.pre x t = emp := rfl

omit [XHost] in
theorem qrC_post (x : Args) (t s : MachineData) : qrC.post x t s = emp := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_qr_step_1"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        qrC.args x s ∧ qrC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (qrC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem qr_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = (Spec.QrStep.qr_step x.a x.b x.d).toBitVec.setWidth 64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    qrC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [qrC_post, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
/-- hiss's `qr_step` as bit-vector operations: hiss's own simp lemmas turn its
`shl` and `shr` into native shifts. -/
theorem qr_step_toBitVec (a b d : UInt32) :
    (Spec.QrStep.qr_step a b d).toBitVec =
      (d.toBitVec ^^^ (a.toBitVec + b.toBitVec)) <<< 16 ||| (d.toBitVec ^^^ (a.toBitVec + b.toBitVec)) >>> 16 := by
  simp [Spec.QrStep.qr_step]

/-- The run from the entry: X86WP steps through the four instructions. Each
writes a 32-bit result, zero-extended: `xor` and `rol` read only the low halves
of their registers, and `lea` adds the whole registers but keeps the low 32
bits of the sum, which depend only on the low halves. So `rax` ends up a
function of the arguments' low 32 bits alone: the bits the contract assumes,
and the only ones SysV specifies. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (qrC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨ha, hb, hd⟩, _, hrs⟩ := hpre
  xrun hk
  xend
  refine qr_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
  · -- `rax` is hiss's `qr_step` of the low halves, as bit-vector operations:
    -- the low 32 bits of the `lea`'s sum are the sum of the low halves, `rol`
    -- is hiss's pair of shifts, and `+` and `^^^` may take their operands in
    -- either order.
    rw [qr_step_toBitVec, ← ha, ← hb, ← hd]
    simp only [BitVec.setWidth_add _ _ (by decide : 32 ≤ 64), BitVec.rotateLeft_def,
      BitVec.add_comm, BitVec.xor_comm]
  · rw [hsp, qrC_pre] at hm; xsep hm

/-- **The emitted `qr_step` meets its contract** on every host that holds its
code, at every placement `k`. -/
theorem qr_step_meets_code {k : Nat} (hk : XInfixAt code k) :
    qrC.Meets 0 (Kraken.Labels.label! "gg_qr_step_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end GooseAsm.QrStep
