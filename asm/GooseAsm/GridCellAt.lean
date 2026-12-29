import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.GridCell

/-!
# `grid_cell_at`: a call, through its callee's proved contract

`grid_cell_at(i, width, origin)`, in the same `text/grid_cell/grid_cell.goose`, is `grid_cell(i,
width) + origin`. B2.2's eligibility rule keeps it in C (its C would inline the call); goose-goose's
`--all` compiled it to `text/grid_cell/grid_cell_at.asm`: `push rbx`, which saves the callee-saved
register it keeps `origin` in and leaves the stack 16-byte aligned for the call, `mov rbx, rdx`, `mov
rdx, rcx` (the stack base, goose-goose's trailing argument, passed on), `call gg_function_1`, `add
eax, ebx`, `pop rbx`, `ret`. hiss's translation of it is a `Res` too, `grid_cell`'s error passed on
by `←`.

`grid_cell_at_meets_code` proves it from `GridCell.grid_cell_meets_code`, the callee's contract, used
at the `call` by X86WP's call rule (`wpS_callHe`, which consumes `Contract.Meets`), so the callee's
code is not stepped through again:

- the call's entry is the callee's: the arguments in `edi` and `esi`, the stack 16-byte aligned, the
  return address and the callee's 16 reserved bytes below `rsp`, the rest of the caller's memory
  framed out;
- after a return the rule gives the callee's `res` (hiss's `grid_cell` succeeded, its value in
  `eax`) and the registers System V keeps (`rbx`, still `origin`, and `rsp`, `rbp`, `r12`..`r15`,
  `afterCall`), and the frame back; the code adds `origin` and returns hiss's `grid_cell_at`;
- the callee's `ends`, its panic, is an exit of the caller as it stands: hiss's `grid_cell` is
  `.divByZero`, so hiss's `grid_cell_at` is too, and control is at `gg_asm_division_by_zero` with
  the caller's frame untouched. So `grid_cell_at`'s contract has the same panic outcome.

The theorem has the callee's placement as a second hypothesis, the code it calls held by the host as
its own placement is: both are placements of code read by `asm_text_nasm_open`, nothing about what
the code does. The callee is assembly, proved; no contract of C code is assumed.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.GridCellAt

/-- The code the proof is about: grid_cell_at.asm, read with grid_cell.asm by `GridCell`'s
`asm_text_nasm_open` (the files goose-goose emitted for one source, pinned by one MANIFEST). -/
abbrev code : Program := GridCell.text.fn.grid_cell_at

-- The same code as its two blocks, the second at `.Lret`; `blocks.code_eq` shows they are the
-- file's program.
asm_blocks blocks of GridCell.text.fn.grid_cell_at

/-- The ghost values of a call: the three `u32` arguments. -/
structure Args where
  i : UInt32
  width : UInt32
  origin : UInt32

variable [XHost]

/-- **`grid_cell_at`'s contract**: it touches no memory below the 32 bytes it reserves (its push,
the return address of its call, the callee's 16); it returns hiss's `grid_cell_at` in `rax`,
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
  lab | .entry => "gg_function_2"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        atC.args x s ∧ atC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8 ∧ Kraken.X64.Stack.EntryAligned s ∧
        StackOK 32 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 32#64) 16 ∗ (atC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- The 32 bytes below the return cell, as grid_cell_at uses them: the callee's 16, the 8 its return
address takes, and the 8 that `push rbx` writes. -/
theorem region32 (r : BitVec 64) :
    memRegion (r - 32#64) 32 =
      memRegion (r - 32#64) 16 ∗ (memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8) := by
  have h1 : memRegion (r - 32#64) 32 = memRegion (r - 32#64) 16 ∗ memRegion (r - 16#64) 16 := by
    have := memRegion_split (r - 32#64) 16 16 (by decide)
    rwa [show r - 32#64 + BitVec.ofNat 64 16 = r - 16#64 by bv_omega] at this
  rw [h1, GridCell.region16]

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem at_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : atC.res x t.noMem st.noMem)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 32 ∗
      (emp ∗ R)) :
    atC.Outcome 32 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [atC_post]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- The run from the entry. X86WP steps through `push rbx` (into the top 8 bytes of the reservation)
and the two moves, then the call goes through `grid_cell`'s contract (`wpS_callHe`): the callee's
16 bytes and its return slot split off the reservation, `rsp` a multiple of 16, `edi` and `esi` the
callee's arguments, its stack grant inside the caller's. After the callee's return, `add eax, ebx`
adds `origin` (in `rbx`, which the callee keeps) to the callee's value, `pop rbx` restores the
caller's `rbx`, and `ret` returns hiss's `grid_cell_at`. The callee's panic is the caller's. -/
theorem r_entry {k k' : Nat} (hk : XInfixAt code k) (hk' : XInfixAt GridCell.code k') (x : Args)
    (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (atC.Outcome 32 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hi, hw, ho⟩, _, hrs, hal, hstk⟩ := hpre
  obtain ⟨hrd32, hwr32⟩ : StackAt 32 s.regs.rsp.toBitVec := hstk
  xrun hk
  -- the call of grid_cell, through its contract: the pushed rbx and the return cell are the frame
  refine X86WP.wpS_callHe (x := ⟨x.i, x.width⟩)
    (F := ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (atC.pre x t.noMem ∗ R))
    (by xtgt) (GridCell.grid_cell_meets_code hk') ?hd ?hmem ?hal ?hdf ?hargs ?hret ?hend ?hacc ?hstk
  case hd => decide
  case hmem =>
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - 8) 8 ∗
      memRegion (s.regs.rsp.toBitVec - 8#64 - 8 - 16#64) 16 ∗ (emp ∗ _)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 - 16#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega,
      show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega]
    xentU
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    simp only [Kraken.X64.Stack.EntryAligned] at hal
    bv_omega
  case hdf => exact hdf
  case hargs => exact ⟨hi, hw⟩
  case hacc => trivial
  case hstk =>
    show RdOK (s.regs.rsp.toBitVec - 8#64 - 8 - BitVec.ofNat 64 16) (16 + 8) ∧
      WrOK (s.regs.rsp.toBitVec - 8#64 - 8 - BitVec.ofNat 64 16) (16 + 8)
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - BitVec.ofNat 64 32 by
      bv_omega]
    exact ⟨hrd32.within (by simp), hwr32.within (by simp)⟩
  case hend =>
    -- the callee's panic: hiss's grid_cell_at fails as its grid_cell does, and the frame is kept
    intro ra' a' s' hends hm'
    obtain ⟨herr, hpc, hal', hdf'⟩ := hends
    refine Runs.done (Or.inl (Or.inr ⟨⟨?_, hpc, hal', hdf'⟩, ?_⟩))
    · show Spec.GridCell.grid_cell_at x.i x.width x.origin = .error .divByZero
      simp only [Spec.GridCell.grid_cell_at,
        show Spec.GridCell.grid_cell x.i x.width = .error .divByZero from herr]
      rfl
    · exact SepProp.Satisfies.mono (SepProp.entails_trans (GridCell.anyHeap_absorb _ _)
        (SepProp.entails_trans (GridCell.anyHeap_absorb _ _) (GridCell.anyHeap_absorb _ _))) hm'
  case hret =>
    -- the callee's return: its value in eax, rbx still origin; then add, pop rbx and ret
    intro s' hres
    obtain ⟨v0, hv0, hrax⟩ := hres
    xrun hk
    xend
    refine at_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl hsaved ⟨rfl, rfl, rfl, rfl⟩
      ⟨v0 + x.origin, ?_, ?_⟩ ?_
    · simp only [Spec.GridCell.grid_cell_at,
        show Spec.GridCell.grid_cell x.i x.width = .ok v0 from hv0, Hiss.bind_ok]
      rfl
    · have hrax' : s'.regs.rax.toBitVec = v0.toBitVec.setWidth 64 := hrax
      show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec + BitVec.setWidth 32 s'.regs.rax.toBitVec) =
        (v0 + x.origin).toBitVec.setWidth 64
      rw [hrax', ho, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
        UInt32.toBitVec_add, BitVec.add_comm]
    · rw [show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec by rw [hsp], region32]
      rw [GridCell.cellC_post, atC_pre] at hm
      xsep hm

/-- **The emitted `grid_cell_at` meets its contract** on every host that holds its code and the code
of `grid_cell` it calls, at every placement of each: it returns hiss's value, or, when hiss's
`grid_cell_at` is `.divByZero`, control reaches the panic routine through the callee. -/
theorem grid_cell_at_meets_code {k k' : Nat} (hk : XInfixAt code k) (hk' : XInfixAt GridCell.code k') :
    atC.Meets 32 (Kraken.Labels.label! "gg_function_2") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  rw [region32] at hmem
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hk' x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc,
      hstk.ret (by decide), hal, hstk⟩
    (by dsimp only [cuts]; xsep hmem)

end GooseAsm.GridCellAt
