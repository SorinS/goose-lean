import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText

/-!
# `add3`: the first routine through the pipeline

`add3(a) = a + 3`, hand-written for x86-64 SysV: the smallest program that
goes through every piece goose-goose's backend will need (Kraken's semantics,
X86WP's rules, a contract, a proof), before the backend emits code itself.
The proof follows Doppio's `lm_get` (ConLecheX86/Prove/Kept/LmGet.lean).
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.Add3

-- The code: the files that text/MANIFEST lists (add3.asm, NASM text), read
-- when this module is built by Graken's NASM code reader, each instruction's AT&T
-- spelling then by Kraken's parser, which must give the same term; each file
-- pinned by its SHA-256 and checked against the allowed instruction forms.
-- The proof is about exactly the file that gets assembled and linked.
asm_text_nasm text from "../text/MANIFEST" sha256 "201a1b7db50995406e923e2f68ec65adad20fcb484b7939127206a9d50c51545" allowed "../text/allowed-instructions.tsv"

/-- The code the proof steps through: the file itself, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.add3

/-- The ghost value of a call: its argument. -/
structure Args where
  a : BitVec 64

variable [XHost]

/-- **`add3`'s contract**: it touches no memory, and returns `a + 3` in `rax`. -/
def add3C : Contract Args where
  pre _ _ := emp
  args x t := t.regs.rdi.toBitVec = x.a
  post _ _ _ := emp
  res x _ s := s.regs.rax.toBitVec = x.a + 3#64

omit [XHost] in
theorem add3C_pre (x : Args) (t : MachineData) : add3C.pre x t = emp := rfl

omit [XHost] in
theorem add3C_post (x : Args) (t s : MachineData) : add3C.post x t s = emp := rfl

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "add3"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        add3C.args x s ∧ add3C.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (add3C.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem a3_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = x.a + 3#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    add3C.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [add3C_post, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (add3C.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, _, hrs⟩ := hpre
  xrun hk
  xend
  refine a3_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
  · rw [← hdi]
  · rw [hsp, add3C_pre] at hm; xsep hm

/-- **`add3` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem add3_meets_code {k : Nat} (hk : XInfixAt code k) :
    add3C.Meets 0 (Kraken.Labels.label! "add3") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end GooseAsm.Add3
