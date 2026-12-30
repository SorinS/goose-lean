import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.HashRounds
import GooseAsm.Blocks
import GooseAsm.Range

/-!
# `hash_rounds`: a loop, through a cut at its head

`text/hash_rounds/hash_rounds.goose` advances `h` by `n` rounds of `h * 31 + 7` with `for i in 0..n`,
a loop whose body never reads its binding. Two tools read that same file:

- goose-goose's assembly backend (B2.5, with `--all`: its loop rule keeps a loop this short in C)
  compiled it to `text/hash_rounds/hash_rounds.asm`, the loop counted down to 0 as B2.4 lays out such
  a loop, rotated, its test at the bottom and a copy before it:

  ```
  gg_hash_rounds_1:  mov rax, rsi        ; r = h
                  test rdi, rdi       ; no round at all for n = 0
                  je .L3
  .L1:            mov rdx, rax        ; a round: (r << 5) - r + 7
                  shl rdx, 5
                  sub rdx, rax
                  lea rax, [rdx+7]
                  add rdi, -1         ; one round fewer to go; its ZF is the test
                  jne .L1
  .L3:            ret
  ```

- hiss translated it to `GooseAsm/Spec/HashRounds.lean`: a `for _h0 in [0 : n.toNat - 0]` over
  Lean's legacy range, in `Id.run do`, the round on a `let mut`. `hash_rounds_eq` makes it `round`
  repeated `n.toNat` times (`Nat.repeat`), through Lean's lemmas from the range to a fold over
  `List.range'` and `GooseAsm.Range.foldl_const` from the fold to the repetition.

`hash_rounds_meets_code` proves the code returns hiss's `hash_rounds` in `rax`. The loop is cut at
its head, `.L1`, a cut for each number of rounds done (`Cut.loop i`), as Doppio cuts its loops: the
fixpoint of X86WP's `Cuts` asks of each cut's region that every run from it reaches the return or a
cut with a smaller measure, so the regions are proved one by one and the loop needs no induction of
its own. At `.loop i` the invariant (`cuts`' `pre`) says: `i` rounds done and at least one to go, `i
< n`; the count in `rdi` is the rounds to go, `n - i`; `rax` is `round` repeated `i` times; and
what the entry gave (`rsp`, the callee-saved registers, the direction flag) is kept. The measure is
the rounds to go, `n - i`, and `n + 1` at the entry.

- From the entry, `xrun` steps to the `je`. Where it jumps, `n = 0` and `ret` returns `h`, hiss's
  value for no round. Where it falls through, it reaches `.L1`, the cut `.loop 0`: no round done,
  `rdi = n`, `rax = h`.
- From `.loop i`, `xrun` steps through one round (X86WP gives `rax <<< 5 - rax + 7`, which
  `round_toBitVec` shows is hiss's round) and `add rdi, -1`. Where `jne` jumps, `rdi - 1 ≠ 0`, so
  `i + 1 < n`: the cut `.loop (i + 1)`, its measure one smaller. Where it falls through, `rdi - 1 =
  0`, so `i + 1 = n`: `ret` returns `round` repeated `n` times, hiss's value.

The count and the bounds are arithmetic of `rdi`'s bits (`bv_omega`): `rdi` is `n - i` as a number,
so `rdi - 1` neither wraps nor is 0 unless `i + 1 = n`. The contract is of the shape the statement
audit knows (64-bit arguments in whole registers, the result in `rax`); `round` and `Nat.repeat`
are the proof's, and appear in the cut table, not in the contract.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.HashRounds

-- The code: the file that text/hash_rounds/MANIFEST lists, exactly as goose-goose emitted it, read
-- when this module is built by Graken's NASM code reader and, on each instruction's AT&T spelling,
-- Kraken's parser, which must agree; pinned by its SHA-256 and checked against the allowed
-- instruction forms. Its `%line` line is an empty line to the reader.
asm_text_nasm text from "../text/hash_rounds/MANIFEST" sha256 "17c420d0c81b940d5053e15bad644313c10b3238ff354eb136457f475640a62b" allowed "../text/allowed-instructions.tsv"

/-- The code the proof is about: the emitted file, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.hash_rounds

-- The same code as its three blocks, at `gg_hash_rounds_1`, `.L1` and `.L3`, for X86WP's tactics to
-- follow the jumps into; `blocks.code_eq` shows they are the file's program.
asm_blocks blocks of text.fn.hash_rounds

/-- The ghost values of a call: the two `u64` arguments. -/
structure Args where
  n : UInt64
  h : UInt64

variable [XHost]

/-- **`hash_rounds`'s contract**: it touches no memory, and returns hiss's `hash_rounds` in `rax`.
Both arguments are 64-bit, in the whole of `rdi` and `rsi`. -/
def roundsC : Contract Args where
  pre _ _ := emp
  args x t := t.regs.rdi.toBitVec = x.n.toBitVec ∧ t.regs.rsi.toBitVec = x.h.toBitVec
  post _ _ _ := emp
  res x _ s := s.regs.rax.toBitVec = (Spec.HashRounds.hash_rounds x.n x.h).toBitVec

omit [XHost] in
theorem roundsC_pre (x : Args) (t : MachineData) : roundsC.pre x t = emp := rfl

omit [XHost] in
theorem roundsC_post (x : Args) (t s : MachineData) : roundsC.post x t s = emp := rfl

/-- One round of the loop's body, as hiss's translation writes it. -/
def round (r : UInt64) : UInt64 := r * 31 + 7

omit [XHost] in
/-- One round, as the code computes it: `shl` by 5 and `sub` make 31 times, `lea` adds 7. -/
theorem round_toBitVec (r : UInt64) : (round r).toBitVec = r.toBitVec <<< 5 - r.toBitVec + 7#64 := by
  rw [round, UInt64.toBitVec_add, UInt64.toBitVec_mul, BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 5 = 32#64 by decide]
  simp only [UInt64.toBitVec_ofNat]
  bv_omega

omit [XHost] in
/-- hiss's `hash_rounds`: `round` repeated `n` times. -/
theorem hash_rounds_eq (n h : UInt64) : Spec.HashRounds.hash_rounds n h = Nat.repeat round n.toNat h := by
  unfold Spec.HashRounds.hash_rounds
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Id.run_bind,
    Id.run_pure]
  rw [Range.foldl_const]
  simp only [List.length_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

/-- The cuts: the entry, and the loop's head with `i` rounds done. -/
inductive Cut | entry | loop (i : Nat)

/-- The cut table. At `.loop i`: `i` rounds done and one at least to go, `n - i` of them in `rdi`,
`round` repeated `i` times in `rax`, the rest as the entry left it; the measure is the rounds to
go. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_hash_rounds_1" | .loop _ => "gg_hash_rounds_1.L1"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        roundsC.args x s ∧ roundsC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop i => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        i < x.n.toNat ∧ s.regs.rdi.toBitVec.toNat = x.n.toNat - i ∧
        s.regs.rax.toBitVec = (Nat.repeat round i x.h).toBitVec ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (roundsC.pre x t.noMem ∗ R))
    | .loop _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (roundsC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => x.n.toNat + 1
    | .loop i => fun _ => x.n.toNat - i

omit [XHost] in
/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem rounds_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = (Spec.HashRounds.hash_rounds x.n x.h).toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗ (emp ∗ R)) :
    roundsC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [roundsC_post, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- The region of the entry: no round when `n = 0`, else into the loop's head, `.loop 0`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (roundsC.Outcome 0 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hn, hh⟩, _, hrs⟩ := hpre
  have hnn : s.regs.rdi.toBitVec.toNat = x.n.toNat := by rw [hn]; rfl
  xrun hk
  · -- the count is not 0: into the loop, no round done yet
    rename_i hne
    have hn0 : s.regs.rdi.toBitVec ≠ 0#64 := by simpa using hne
    xcut (.loop 0)
    · refine ⟨hsp, hsaved, hdf, hkept, by bv_omega, by rw [hnn]; rfl, hh, hrs⟩
    · exact hm
    · show x.n.toNat - 0 < x.n.toNat + 1
      omega
  · -- a count of 0: no round, the argument returned
    rename_i hz
    xend
    have h0 : x.n.toNat = 0 := by bv_omega
    refine rounds_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · show s.regs.rsi.toBitVec = _
      rw [hash_rounds_eq, h0, hh]
      rfl
    · rw [hsp, roundsC_pre] at hm; xsep hm

/-- The region of the loop's head with `i` rounds done: one round, then back to the head with `i + 1`
done (a smaller measure), or, the count at 0, the return of hiss's value. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (roundsC.Outcome 0 x R ra t) (.loop i) := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hi, hdi, hax, hrs⟩ := hpre
  xrun hk
  · -- the count not yet 0: one round more, back to the head
    rename_i hne
    have h1 : s.regs.rdi.toBitVec - 1#64 ≠ 0#64 := by simpa using hne
    xcut (.loop (i + 1))
    · refine ⟨hsp, hsaved, hdf, hkept, by bv_omega, by bv_omega, ?_, hrs⟩
      show s.regs.rax.toBitVec <<< 5 - s.regs.rax.toBitVec + 7#64 = (Nat.repeat round (i + 1) x.h).toBitVec
      rw [hax]
      exact (round_toBitVec _).symm
    · exact hm
    · show x.n.toNat - (i + 1) < x.n.toNat - i
      omega
  · -- the count reaches 0: that round was the last, hiss's value returned
    rename_i hz
    xend
    have hlast : i + 1 = x.n.toNat := by bv_omega
    refine rounds_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ ?_
    · show s.regs.rax.toBitVec <<< 5 - s.regs.rax.toBitVec + 7#64 = _
      rw [hash_rounds_eq, ← hlast, hax]
      exact (round_toBitVec _).symm
    · rw [hsp, roundsC_pre] at hm; xsep hm

/-- **The emitted `hash_rounds` meets its contract** on every host that holds its code, at every
placement `k`. -/
theorem hash_rounds_meets_code {k : Nat} (hk : XInfixAt code k) :
    roundsC.Meets 0 (Kraken.Labels.label! "gg_hash_rounds_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end GooseAsm.HashRounds
