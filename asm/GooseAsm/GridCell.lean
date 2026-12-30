import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.GridCell
import GooseAsm.Blocks
import GooseAsm.Div

/-!
# `grid_cell`: a division, and its panic

`text/grid_cell/grid_cell.goose` packs the row and the column of cell `i` of a grid `width` columns
wide into one `u32`, `(i / width) << 16 | i % width`. Two tools read that same file:

- goose-goose's assembly backend (B2.2's division; the file is B2.5's, 24fd64d) compiled
  `grid_cell` to `text/grid_cell/grid_cell.asm`: `test esi, esi` and `je .Lpanic`, then `mov eax,
  edi`, `xor edx, edx` and one `div esi` for both the quotient (`eax`) and the remainder (`edx`),
  `shl eax, 16`, `or eax, edx`, a `nop` and `ret`. Fifteen `nop`s after the `ret` start the cold
  panic path at a multiple of 16 bytes; no path runs them. At `.Lpanic`, `sub rsp, 8` aligns the
  stack and `call gg_asm_division_by_zero` enters the C runtime's panic routine, which never
  returns;
- hiss translated it to `GooseAsm/Spec/GridCell.lean`: `grid_cell` is a `Hiss.Res UInt32`, its `/`
  and `%` are `Hiss.div` and `Hiss.emod` joined by `←`, `.error .divByZero` for a zero `width`.

`grid_cell_meets_code` proves both paths against that `Res`. The contract's `res` is the return:
hiss's `grid_cell` succeeds and `rax` holds its value, zero-extended. Its `ends` is the panic, the
one other way the code may stop: hiss's `grid_cell` is the error `.divByZero`, and control is at
the entry of `gg_asm_division_by_zero`, entered by a call as System V enters a function (the stack
8 below a multiple of 16, the direction flag clear) and with the caller's frame `R` untouched. That
routine takes no argument: it is `gg_fail("division by zero")`, the call the C's `gg_udiv` makes on
a zero divisor, and it exits. The theorem stops at its entry: what it prints and that it does not
return are the C runtime's, checked by the link test, not proved here.

No precondition excludes a zero `width`: every input either returns hiss's value or reaches the
panic routine, and which one is hiss's `Res`.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.GridCell

-- The code: the files that text/grid_cell/MANIFEST lists, grid_cell.asm and grid_cell_at.asm,
-- exactly as goose-goose emitted them, read when this module is built by Graken's NASM code reader and,
-- on each instruction's AT&T spelling, Kraken's parser, which must agree; pinned by its SHA-256 and
-- checked against the allowed instruction forms. The files call one function outside them, the C
-- runtime's panic routine, which only `asm_text_nasm_open` admits, and only as named here.
asm_text_nasm_open text from "../text/grid_cell/MANIFEST" sha256 "42e4539ea396aecb518c16d75c7a5ada53453bcdcec4c41088efe66f8313243a" allowed "../text/allowed-instructions.tsv" outside ["gg_asm_division_by_zero"]

/-- The code the proof is about: grid_cell.asm, as `asm_text_nasm_open` declared it. -/
abbrev code : Program := text.fn.grid_cell

-- The same code as its two blocks, the second at `.Lpanic`, for X86WP's tactics to follow the
-- `je` into; `blocks.code_eq` shows they are the file's program.
asm_blocks blocks of text.fn.grid_cell

/-- The ghost values of a call: the two `u32` arguments. -/
structure Args where
  i : UInt32
  width : UInt32

variable [XHost]

/-- **`grid_cell`'s contract**: it touches no memory below the 16 bytes it reserves; it returns
hiss's `grid_cell` in `rax`, zero-extended, when that succeeds; and its one other outcome is the
panic, when hiss's `grid_cell` is `.divByZero`: control at `gg_asm_division_by_zero`, entered as
System V enters a function. Only the low 32 bits of `rdi` and `rsi` are assumed. -/
def cellC : Contract Args where
  pre _ _ := emp
  args x t := t.regs.rdi.toBitVec.setWidth 32 = x.i.toBitVec ∧ t.regs.rsi.toBitVec.setWidth 32 = x.width.toBitVec
  post _ _ _ := emp
  res x _ s := ∃ v, Spec.GridCell.grid_cell x.i x.width = .ok v ∧ s.regs.rax.toBitVec = v.toBitVec.setWidth 64
  ends x _ pc s := Spec.GridCell.grid_cell x.i x.width = .error .divByZero ∧
    pc = Kraken.Labels.label! "gg_asm_division_by_zero" ∧ Kraken.X64.Stack.EntryAligned s ∧ s.df = false

theorem cellC_pre (x : Args) (t : MachineData) : cellC.pre x t = emp := rfl

theorem cellC_post (x : Args) (t s : MachineData) : cellC.post x t s = emp := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_grid_cell_1"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        cellC.args x s ∧ cellC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ Kraken.X64.Stack.EntryAligned s ∧
        WrOK (s.regs.rsp.toBitVec - 16#64) 16
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (cellC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- hiss's `grid_cell` of a width whose bits are not zero: it succeeds, with the bits the code
computes, the quotient shifted left by 16 or the remainder. -/
theorem grid_cell_ok (i w : UInt32) (hw : w.toBitVec ≠ 0) :
    Spec.GridCell.grid_cell i w =
      .ok (UInt32.ofBitVec ((i.toBitVec / w.toBitVec) <<< 16 ||| i.toBitVec % w.toBitVec)) := by
  simp only [Spec.GridCell.grid_cell, Div.UInt32.div_ok i w hw, Div.UInt32.emod_ok i w hw,
    Hiss.shl_u32_nat_eq, Hiss.bind_ok]
  rfl

omit [XHost] in
/-- hiss's `grid_cell` of a zero width: the abort `.divByZero`, the `/`'s. -/
theorem grid_cell_zero (i w : UInt32) (hw : w.toBitVec = 0) :
    Spec.GridCell.grid_cell i w = .error .divByZero := by
  simp only [Spec.GridCell.grid_cell, Div.UInt32.div_zero i w hw]
  rfl

omit [XHost] in
/-- The 16 bytes below the return cell, as the panic path uses them: the 8 that `call` writes its
return address to, below the 8 that `sub rsp, 8` steps over. -/
theorem region16 (r : BitVec 64) :
    memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have := memRegion_split (r - 16#64) 8 8 (by decide)
  rwa [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at this

omit [XHost] in
/-- `anyHeap` takes in what stands beside it: at an `ends` outcome, everything but the caller's frame
is `anyHeap`. -/
theorem anyHeap_absorb (P R : SepProp) : anyHeap ∗ (P ∗ R) ⊢ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem cell_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : cellC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
      (emp ∗ R)) :
    cellC.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [cellC_post]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- The run from the entry. X86WP steps through the test and follows both ways of the `je`. Where it
falls through, the divisor's low half is not zero, which is what `div`'s rule asks besides `edx = 0`
from the `xor`: `eax` gets the quotient and `edx` the remainder of the low halves, `shl` and `or`
combine them, and `ret` returns hiss's value. Where it jumps, the low half of `rsi`, the width, is
zero: `sub rsp, 8` and the `call` write the return address into the reservation's lower 8 bytes and
enter `gg_asm_division_by_zero` at a stack 8 below a multiple of 16, which is the contract's `ends`
(`wpS_call_endH`, a call that is an exit of the code). -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (cellC.Outcome 16 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hi, hw⟩, _, hrs, hal, hwr⟩ := hpre
  xrun hk
  · -- the return: hiss's value, from the quotient and remainder of the low halves
    rename_i hne _ _ _ _ _
    xend
    have hw0 : x.width.toBitVec ≠ 0 := by rw [← hw]; simpa using hne
    refine cell_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨_, grid_cell_ok x.i x.width hw0, ?_⟩ ?_
    · simp only [hi, hw]
    · rw [hsp, cellC_pre] at hm; xsep hm
  · -- `div`'s rule: `xor edx, edx` left edx zero
    rfl
  · -- `div`'s rule: the divisor is not zero where `je` fell through
    rename_i hne _
    show BitVec.setWidth 32 s.regs.rsi.toBitVec ≠ 0
    simpa using hne
  · -- the panic: a zero width, and the call of the panic routine as an exit
    rename_i hz
    have hw0 : x.width.toBitVec = 0 := by rw [← hw]; exact hz
    refine X86WP.Mech.wpS_call_endH (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (cellC.pre x t.noMem ∗ R)) (by xtgt) ?hP ?hend ?hw
    case hP =>
      show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - 8) 8 ∗ _
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega, region16]
      xentU
    case hend =>
      intro m' ra' hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨grid_cell_zero x.i x.width hw0, Int64.ofBitVec_toBitVec _, ?_, hdf⟩, ?_⟩))
      · show ((s.regs.rsp.toBitVec - 8#64) - 8).toNat % 16 = 8
        simp only [Kraken.X64.Stack.EntryAligned] at hal
        bv_omega
      · exact SepProp.Satisfies.mono (SepProp.entails_trans (anyHeap_absorb _ _)
          (SepProp.entails_trans (anyHeap_absorb _ _) (anyHeap_absorb _ _))) hm'
    case hw =>
      show WrOK (s.regs.rsp.toBitVec - 8#64 - 8) 8
      xacc

/-- **The emitted `grid_cell` meets its contract** on every host that holds its code, at every
placement `k`: it returns hiss's value, or, when hiss's `grid_cell` is `.divByZero`, enters the
panic routine. -/
theorem grid_cell_meets_code {k : Nat} (hk : XInfixAt code k) :
    cellC.Meets 16 (Kraken.Labels.label! "gg_grid_cell_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide), hal, hstk.2.within (by simp)⟩
    hmem

end GooseAsm.GridCell
