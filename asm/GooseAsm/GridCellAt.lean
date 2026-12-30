import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.GridCell

/-!
# `grid_cell_at`: a call tree inlined, with its callee's panic

`grid_cell_at(i, width, origin)`, in the same `text/grid_cell/grid_cell.goose`, is `grid_cell(i,
width) + origin`. Since B2.4 goose-goose inlines a callee its C compilers would inline (here one
called from one place, of a few nodes), so `text/grid_cell/grid_cell_at.asm` holds no call: `mov r8,
rdx` keeps `origin` in a register that the callee's code, now its own, leaves alone; then
`grid_cell`'s code, `test esi, esi` and `je .Lpanic`, `mov eax, edi`, `xor edx, edx`, `div esi`,
`shl eax, 16`, `or eax, edx`; then `add eax, r8d` and `ret`. At `.Lpanic`, the inlined division's
panic path, `sub rsp, 8` and `call gg_asm_division_by_zero`. The `nop`s between the `ret` and
`.Lpanic` are padding, which no path runs. hiss's translation of it is a `Res` too, `grid_cell`'s
error passed on by `←`.

`grid_cell_at_meets_code` steps through the whole tree, as `GridCell` steps through `grid_cell`:
where `je` falls through, `div` gives the quotient and the remainder of the low halves, and the code
returns hiss's `grid_cell_at`, its `grid_cell` (`GridCell.grid_cell_ok`) plus `origin`; where it
jumps, hiss's `grid_cell` is `.divByZero` (`GridCell.grid_cell_zero`), so hiss's `grid_cell_at` is
too, and the call of the panic routine is the contract's `ends`, the panic outcome. The callee's
code is not called, so no callee's contract is used: the tree is one routine.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.GridCellAt

/-- The code the proof is about: grid_cell_at.asm, read with grid_cell.asm by `GridCell`'s
`asm_text_nasm_open` (the files goose-goose emitted for one source, pinned by one MANIFEST). -/
abbrev code : Program := GridCell.text.fn.grid_cell_at

-- The same code as its two blocks, the second at `.Lpanic`; `blocks.code_eq` shows they are the
-- file's program.
asm_blocks blocks of GridCell.text.fn.grid_cell_at

/-- The ghost values of a call: the three `u32` arguments. -/
structure Args where
  i : UInt32
  width : UInt32
  origin : UInt32

variable [XHost]

/-- **`grid_cell_at`'s contract**: it touches no memory below the 16 bytes it reserves (its panic
path's alignment and the return address of its call); it returns hiss's `grid_cell_at` in `rax`,
zero-extended, when that succeeds; and its one other outcome is the panic, when hiss's
`grid_cell_at` is `.divByZero`. Only the low 32 bits of `rdi`, `rsi` and `rdx` are assumed. -/
def atC : Contract Args where
  pre _ _ := emp
  args x t := t.regs.rdi.toBitVec.setWidth 32 = x.i.toBitVec ∧ t.regs.rsi.toBitVec.setWidth 32 = x.width.toBitVec ∧
    t.regs.rdx.toBitVec.setWidth 32 = x.origin.toBitVec
  post _ _ _ := emp
  res x _ s := ∃ v, Spec.GridCell.grid_cell_at x.i x.width x.origin = .ok v ∧
    s.regs.rax.toBitVec = v.toBitVec.setWidth 64
  ends x _ pc s := Spec.GridCell.grid_cell_at x.i x.width x.origin = .error .divByZero ∧
    pc = Kraken.Labels.label! "gg_asm_division_by_zero" ∧ Kraken.X64.Stack.EntryAligned s ∧ s.df = false

theorem atC_pre (x : Args) (t : MachineData) : atC.pre x t = emp := rfl

theorem atC_post (x : Args) (t s : MachineData) : atC.post x t s = emp := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_grid_cell_at_2"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        atC.args x s ∧ atC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ Kraken.X64.Stack.EntryAligned s ∧
        WrOK (s.regs.rsp.toBitVec - 16#64) 16
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (atC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- hiss's `grid_cell_at` where its `grid_cell` succeeds: that value plus `origin`. -/
theorem grid_cell_at_ok (i w o v : UInt32) (h : Spec.GridCell.grid_cell i w = .ok v) :
    Spec.GridCell.grid_cell_at i w o = .ok (v + o) := by
  simp only [Spec.GridCell.grid_cell_at, h, Hiss.bind_ok]
  rfl

omit [XHost] in
/-- hiss's `grid_cell_at` where its `grid_cell` aborts: the same abort. -/
theorem grid_cell_at_error (i w o : UInt32) (h : Spec.GridCell.grid_cell i w = .error .divByZero) :
    Spec.GridCell.grid_cell_at i w o = .error .divByZero := by
  simp only [Spec.GridCell.grid_cell_at, h]
  rfl

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem at_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : atC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
      (emp ∗ R)) :
    atC.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [atC_post]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- The run from the entry. X86WP steps through `mov r8, rdx`, the test, and follows both ways of
the `je`. Where it falls through, the divisor's low half is not zero, which is what `div`'s rule
asks besides `edx = 0` from the `xor`: `eax` gets the quotient and `edx` the remainder of the low
halves, `shl` and `or` combine them into hiss's `grid_cell`, `add eax, r8d` adds the low half of
the entry's `rdx`, `origin`, and `ret` returns hiss's `grid_cell_at`. Where it jumps, the low half
of `rsi`, the width, is zero: `sub rsp, 8` and the `call` write the return address into the
reservation's lower 8 bytes and enter `gg_asm_division_by_zero` at a stack 8 below a multiple of
16, which is the contract's `ends` (`wpS_call_endH`, a call that is an exit of the code). -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (atC.Outcome 16 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hi, hw, ho⟩, _, hrs, hal, hwr⟩ := hpre
  xrun hk
  · -- the return: hiss's grid_cell, from the quotient and remainder of the low halves, plus origin
    rename_i hne _ _ _ _ _
    xend
    have hw0 : x.width.toBitVec ≠ 0 := by rw [← hw]; simpa using hne
    refine at_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨_, grid_cell_at_ok x.i x.width x.origin _ (GridCell.grid_cell_ok x.i x.width hw0), ?_⟩ ?_
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec + _) = _
      rw [hi, hw, ho, UInt32.toBitVec_add, BitVec.add_comm]
    · rw [hsp, atC_pre] at hm; xsep hm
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
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ (atC.pre x t.noMem ∗ R)) (by xtgt) ?hP ?hend ?hw
    case hP =>
      show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - 8) 8 ∗ _
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega, GridCell.region16]
      xentU
    case hend =>
      intro m' ra' hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨grid_cell_at_error x.i x.width x.origin
        (GridCell.grid_cell_zero x.i x.width hw0), Int64.ofBitVec_toBitVec _, ?_, hdf⟩, ?_⟩))
      · show ((s.regs.rsp.toBitVec - 8#64) - 8).toNat % 16 = 8
        simp only [Kraken.X64.Stack.EntryAligned] at hal
        bv_omega
      · exact SepProp.Satisfies.mono (SepProp.entails_trans (GridCell.anyHeap_absorb _ _)
          (SepProp.entails_trans (GridCell.anyHeap_absorb _ _) (GridCell.anyHeap_absorb _ _))) hm'
    case hw =>
      show WrOK (s.regs.rsp.toBitVec - 8#64 - 8) 8
      xacc

/-- **The emitted `grid_cell_at` meets its contract** on every host that holds its code, at every
placement `k`: it returns hiss's value, or, when hiss's `grid_cell_at` is `.divByZero`, enters the
panic routine. -/
theorem grid_cell_at_meets_code {k : Nat} (hk : XInfixAt code k) :
    atC.Meets 16 (Kraken.Labels.label! "gg_grid_cell_at_2") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide), hal, hstk.2.within (by simp)⟩
    hmem

end GooseAsm.GridCellAt
