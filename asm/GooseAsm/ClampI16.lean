import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.ClampI16
import GooseAsm.Flags

/-!
# `clamp_i16`: two selects, of 16-bit signed arguments

`text/clamp_i16/clamp_i16.goose` clamps an `i16` sample `x` to `lo..hi`, with
two `if`s that return early. Two tools read that same file:

- goose-goose's assembly backend (B2.1) compiled it to
  `text/clamp_i16/clamp_i16.asm`: each `if` a select, `cmp` and `cmov`, the
  second test first and turned around (`x ≤ hi` keeps `x`), then `mov eax, edx`;
- hiss translated it to `GooseAsm/Spec/ClampI16.lean`, the specification.

`clamp_i16_meets_code` proves the emitted code meets the SysV contract whose
result is hiss's `clamp_i16`. The code compares the whole of `edi`, `esi` and
`edx`, so it relies on the narrow-args convention: the caller extends each
`i16` to 32 bits, with its sign, as both C compilers do at every call site. The
contract assumes exactly that, and no more: nothing above bit 31.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.ClampI16

-- The code: the file that text/clamp_i16/MANIFEST lists, exactly as goose-goose
-- emitted it, read when this module is built by Graken's NASM code reader and, on
-- each instruction's AT&T spelling, Kraken's parser, which must agree; pinned
-- by its SHA-256 and checked against the allowed instruction forms.
asm_text_nasm text from "../text/clamp_i16/MANIFEST" sha256 "444989f8ba2d0cb3f51cd4d0b3b79befe4deeba1a844b5fb634a9502ef12e258" allowed "../text/allowed-instructions.tsv"

/-- The code the proof steps through: the emitted file, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.clamp_i16

/-- The ghost values of a call: the three `i16` arguments, named as in the source. -/
structure Args where
  x : Int16
  lo : Int16
  hi : Int16

variable [XHost]

/-- **`clamp_i16`'s contract**: it touches no memory, and returns hiss's
`clamp_i16` in the low 16 bits of `rax`, nothing promised above (callers extend
an `i16` result themselves). The narrow-args convention: `edi`, `esi` and `edx`
hold the arguments sign-extended to 32 bits; nothing is assumed of the upper
halves of `rdi`, `rsi` and `rdx`. -/
def clampC : Contract Args where
  pre _ _ := emp
  args g t := t.regs.rdi.toBitVec.setWidth 32 = g.x.toBitVec.signExtend 32 ∧
    t.regs.rsi.toBitVec.setWidth 32 = g.lo.toBitVec.signExtend 32 ∧
    t.regs.rdx.toBitVec.setWidth 32 = g.hi.toBitVec.signExtend 32
  post _ _ _ := emp
  res g _ s := s.regs.rax.toBitVec.setWidth 16 = (Spec.ClampI16.clamp_i16 g.x g.lo g.hi).toBitVec

omit [XHost] in
theorem clampC_pre (g : Args) (t : MachineData) : clampC.pre g t = emp := rfl

omit [XHost] in
theorem clampC_post (g : Args) (t s : MachineData) : clampC.post g t s = emp := rfl

inductive Cut | entry

def cuts (g : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_clamp_i16_1"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        clampC.args g s ∧ clampC.acc g s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (clampC.pre g t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem clamp_ret {g : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec.setWidth 16 = (Spec.ClampI16.clamp_i16 g.x g.lo g.hi).toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    clampC.Outcome 0 g R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [clampC_post, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

omit [XHost] in
/-- hiss's `clamp_i16` on the bits, as the code computes it: its two early
returns are nested `if`s, its comparisons are signed comparisons of the bits, and
its second test is turned around, `x ≤ hi` keeping `x` where the source's
`x > hi` returns `hi`. -/
theorem clamp_i16_toBitVec (x lo hi : Int16) :
    (Spec.ClampI16.clamp_i16 x lo hi).toBitVec =
      if x.toBitVec.slt lo.toBitVec then lo.toBitVec
      else if x.toBitVec.sle hi.toBitVec then x.toBitVec else hi.toBitVec := by
  simp [Spec.ClampI16.clamp_i16, Flags.Int16.lt_iff_slt, BitVec.sle_eq_not_slt]
  cases x.toBitVec.slt lo.toBitVec <;> cases hi.toBitVec.slt x.toBitVec <;> rfl

/-- The run from the entry: X86WP steps through the six instructions. `cmp edi,
edx` and `cmovle edx, edi` leave `edx` the smaller of `x` and `hi`, `cmp edi, esi`
and `cmovl edx, esi` replace it with `lo` where `x` is below `lo`, and `mov eax,
edx` returns it; each `cmov` writes its 32-bit register, zero-extended, whether
or not it moves. With the arguments sign-extended, the signed 32-bit comparisons
are the 16-bit ones, and the low 16 bits of the result are the 16-bit value
chosen. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (g : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts g R ra t).Region (clampC.Outcome 0 g R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hx, hlo, hhi⟩, _, hrs⟩ := hpre
  xrun hk
  xend
  refine clamp_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
  · -- `rax` is two nested selects of the sign-extended arguments, on signed
    -- comparisons of them: those are the comparisons of the arguments, and the
    -- low 16 bits of each choice are the argument chosen.
    simp only [hx, hlo, hhi, Flags.slt_signExtend (by decide : 16 ≤ 32),
      Flags.sle_signExtend (by decide : 16 ≤ 32), BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64)]
    rw [clamp_i16_toBitVec]
    by_cases h1 : g.x.toBitVec.slt g.lo.toBitVec = true <;>
      by_cases h2 : g.x.toBitVec.sle g.hi.toBitVec = true <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Flags.setWidth_signExtend (by decide : 16 ≤ 32)]
  · rw [hsp, clampC_pre] at hm; xsep hm

/-- **The emitted `clamp_i16` meets its contract** on every host that holds its
code, at every placement `k`. -/
theorem clamp_i16_meets_code {k : Nat} (hk : XInfixAt code k) :
    clampC.Meets 0 (Kraken.Labels.label! "gg_clamp_i16_1") := by
  intro g R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts g R ra t).runs_label (fun | .entry => r_entry hk g R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end GooseAsm.ClampI16
