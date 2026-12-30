import X86WP.Loop.Tactic
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.HashRounds
import GooseAsm.Blocks
import GooseAsm.Range

/-!
# `hash_rounds`: a loop unrolled eight times, through a cut at each of its two loops' heads

`text/hash_rounds/hash_rounds.goose` advances `h` by `n` rounds of `h * 31 + 7` with `for i in 0..n`,
a loop whose body never reads its binding. Two tools read that same file:

- goose-goose's assembly backend (B2.6, which unrolls a short counted loop and folds its copies, so
  that its loop rule takes this one: `--leaves` writes the file as `--all` does) compiled it to
  `text/hash_rounds/hash_rounds.asm`. Eight rounds fold into one product and one sum, `r * 31^8 + 7 *
  (31^8 - 1) / 30`, whose two 64-bit constants are hoisted into `r9` and `r8` before the loops. The
  code is two loops, each counted down to 0 and rotated as B2.4 lays a loop out, its test at the
  bottom and a copy before it: first the `n mod 8` rounds left over, one at a time, then the `n / 8`
  turns of eight:

  ```
  gg_hash_rounds_1:  mov rax, rsi        ; r = h
                  mov r8, 199007908736   ; 7 * (31^8 - 1) / 30, eight rounds' sum
                  mov r9, 852891037441   ; 31^8, eight rounds' product
                  test rdi, rdi          ; no round at all for n = 0
                  je .L1
                  mov rdx, rdi
                  and rdx, 7             ; the rounds left over, n mod 8
                  shr rdi, 3             ; the turns of eight, n / 8
                  test rdx, rdx
                  je .L3
  .L4:            mov rsi, rax           ; a round: (r << 5) - r + 7
                  shl rsi, 5
                  sub rsi, rax
                  lea rax, [rsi+7]
                  add rdx, -1            ; one round fewer to go; its ZF is the test
                  jne .L4
  .L3:            test rdi, rdi          ; no turn of eight for n < 8
                  je .L1
  .L6:            imul rax, r9           ; eight rounds: r * 31^8 + 7 * (31^8 - 1) / 30
                  add rax, r8
                  add rdi, -1            ; one turn fewer to go; its ZF is the test
                  jne .L6
  .L1:            ret
  ```

- hiss translated it to `GooseAsm/Spec/HashRounds.lean`: a `for _h0 in [0 : n.toNat - 0]` over
  Lean's legacy range, in `Id.run do`, the round on a `let mut`. `hash_rounds_eq` makes it `round`
  repeated `n.toNat` times (`Nat.repeat`), through Lean's lemmas from the range to a fold over
  `List.range'` and `GooseAsm.Range.foldl_const` from the fold to the repetition.

`hash_rounds_meets_code` proves the code returns hiss's `hash_rounds` in `rax`. Each loop is cut at its
head, a cut for each number of trips done, as Doppio cuts its loops: `Cut.rem j` at `.L4`, `j` of the
rounds left over done, and `Cut.unr q` at `.L6`, `q` turns of eight done; the return is a cut of its
own, `Cut.done` at `.L1`. The fixpoint of X86WP's `Cuts` asks of each cut's region that every run from
it reaches the return or a cut with a smaller measure, so the regions are proved one by one and the
loops need no induction of their own. With `N` the number `n.toNat`, the invariants (`cuts`' `pre`)
say:

- at `.rem j`: `j < N % 8`; `rdx` is `N % 8 - j`, the rounds left over to go, and `rdi` is `N / 8`;
  `rax` is `round` repeated `j` times;
- at `.unr q`: `q < N / 8`; `rdi` is `N / 8 - q`, the turns to go; `rax` is `round` repeated `8 * q +
  N % 8` times;
- at both, `r8` and `r9` hold the two constants, which the entry puts there and no trip writes;
- at `.done`, `rax` is hiss's value;
- at every cut, what the entry gave (`rsp`, the callee-saved registers, the direction flag) is kept.

The measure is `N + 3` at the entry, `N % 8 - j + N / 8 + 2` at `.rem j`, `N / 8 - q + 1` at `.unr q`
and 0 at `.done`, smaller at every cut a run reaches.

- From the entry, `xrun` steps to the first `je`. Where it jumps, `n = 0`: `.done`, with `h`, hiss's
  value for no round. Where it falls through, the code splits the count (`and7` and `shr3` make the
  registers `N % 8` and `N / 8` as numbers); with rounds left over it reaches `.rem 0`; with none it
  follows `je .L3` to the second test and into `.unr 0` (`N / 8 = 0` too would make `n = 0`, which the
  first test ruled out).
- From `.rem j`, `xrun` steps through one round (`round_toBitVec`) and `add rdx, -1`. Where `jne`
  jumps, `.rem (j + 1)`. Where it falls through, `j + 1 = N % 8`: the second test leads into `.unr 0`
  or, for `N < 8`, to `.done`, `round` repeated `N % 8 = N` times.
- From `.unr q`, `xrun` steps through one turn: `imul` by `r9` and `add` of `r8` make `r8 + rax *
  r9`, which `round8_toBitVec` shows is `round` repeated eight times, the composition lemma (`round8`),
  so `round` repeated `8 * (q + 1) + N % 8` times (`rounds_turn`, by `Range.repeat_add`). That value is
  rewritten into the state before `xcut`, as `fnv1a` rewrites its product. Where `jne` jumps, `.unr (q +
  1)`; where it falls through, `q + 1 = N / 8`, and `.done`: `8 * (N / 8) + N % 8 = N` rounds
  (`rounds_all`).
- From `.done`, `ret`.

The counts and the bounds are arithmetic of the registers' bits (`bv_omega`, `omega`). The contract is
of the shape the statement audit knows (64-bit arguments in whole registers, the result in `rax`);
`round`, `Nat.repeat` and the constants are the proof's, and appear in the cut table, not in the
contract.
-/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.HashRounds

-- The code: the file that text/hash_rounds/MANIFEST lists, exactly as goose-goose emitted it, read
-- when this module is built by Graken's NASM code reader and, on each instruction's AT&T spelling,
-- Kraken's parser, which must agree; pinned by its SHA-256 and checked against the allowed
-- instruction forms. Its `%line` lines are empty lines to the reader.
asm_text_nasm text from "../text/hash_rounds/MANIFEST" sha256 "3d6ef7c4869f38db7a97e6818db91238ce2d7a3440fd1202c814d530a8af46f3" allowed "../text/allowed-instructions.tsv"

/-- The code the proof is about: the emitted file, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.hash_rounds

-- The same code as its five blocks, at `gg_hash_rounds_1`, `.L4`, `.L3`, `.L6` and `.L1`, for X86WP's
-- tactics to follow the jumps into; `blocks.code_eq` shows they are the file's program.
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
/-- **The composition lemma**: eight rounds are one product, by `31 ^ 8 = 852891037441`, and one sum,
`7 * (31 ^ 8 - 1) / 30 = 199007908736`, the two constants goose-goose keeps in `r9` and `r8`. -/
theorem round8 (r : UInt64) : Nat.repeat round 8 r = r * 852891037441 + 199007908736 := by
  simp only [Nat.repeat, round, UInt64.add_mul, UInt64.mul_assoc, UInt64.add_assoc]
  rfl

omit [XHost] in
/-- Eight rounds, as the unrolled loop computes them, `imul rax, r9` and `add rax, r8`, the operands in
the order X86WP writes `add`'s sum (source + destination). -/
theorem round8_toBitVec (r : UInt64) :
    (Nat.repeat round 8 r).toBitVec = 199007908736#64 + r.toBitVec * 852891037441#64 := by
  rw [round8, UInt64.toBitVec_add, UInt64.toBitVec_mul, BitVec.add_comm]
  rfl

omit [XHost] in
/-- The count's split: `and` with 7 leaves `n mod 8`, the rounds left over. -/
theorem and7 (r : BitVec 64) : (r &&& 7#64).toNat = r.toNat % 8 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact Nat.and_two_pow_sub_one_eq_mod r.toNat 3

omit [XHost] in
/-- The count's split: `shr` by 3 leaves `n / 8`, the turns of eight. -/
theorem shr3 (r : BitVec 64) : (r >>> 3).toNat = r.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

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

omit [XHost] in
/-- One turn of eight more, after `q` turns and the `r` rounds left over. -/
theorem rounds_turn (q r : Nat) (h : UInt64) :
    Nat.repeat round 8 (Nat.repeat round (8 * q + r) h) = Nat.repeat round (8 * (q + 1) + r) h := by
  rw [← Range.repeat_add, show 8 + (8 * q + r) = 8 * (q + 1) + r by omega]

omit [XHost] in
/-- Every turn of eight and every round left over: hiss's value. -/
theorem rounds_all (n h : UInt64) :
    Nat.repeat round (8 * (n.toNat / 8) + n.toNat % 8) h = Spec.HashRounds.hash_rounds n h := by
  rw [Nat.div_add_mod, hash_rounds_eq]

/-- The cuts: the entry, the loop of the rounds left over with `j` of them done, the loop of the turns
of eight with `q` of them done, and the return. -/
inductive Cut | entry | rem (j : Nat) | unr (q : Nat) | done

/-- The cut table. At `.rem j`: `j` of the `N % 8` rounds left over done and one at least to go, the
rest of them in `rdx`, the `N / 8` turns of eight in `rdi`, `round` repeated `j` times in `rax`. At
`.unr q`: `q` turns done and one at least to go, the rest of them in `rdi`, `round` repeated `8 * q + N
% 8` times in `rax`. At both, the two constants in `r8` and `r9`. At `.done`: hiss's value in `rax`.
At every cut, the rest as the entry left it; the measure goes down along every path. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "gg_hash_rounds_1" | .rem _ => "gg_hash_rounds_1.L4" | .unr _ => "gg_hash_rounds_1.L6"
    | .done => "gg_hash_rounds_1.L1"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        roundsC.args x s ∧ roundsC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .rem j => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        j < x.n.toNat % 8 ∧ s.regs.rdx.toBitVec.toNat = x.n.toNat % 8 - j ∧
        s.regs.rdi.toBitVec.toNat = x.n.toNat / 8 ∧ s.regs.rax.toBitVec = (Nat.repeat round j x.h).toBitVec ∧
        s.regs.r8.toBitVec = 199007908736#64 ∧ s.regs.r9.toBitVec = 852891037441#64 ∧
        RdOK s.regs.rsp.toBitVec 8
    | .unr q => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        q < x.n.toNat / 8 ∧ s.regs.rdi.toBitVec.toNat = x.n.toNat / 8 - q ∧
        s.regs.rax.toBitVec = (Nat.repeat round (8 * q + x.n.toNat % 8) x.h).toBitVec ∧
        s.regs.r8.toBitVec = 199007908736#64 ∧ s.regs.r9.toBitVec = 852891037441#64 ∧
        RdOK s.regs.rsp.toBitVec 8
    | .done => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rax.toBitVec = (Spec.HashRounds.hash_rounds x.n x.h).toBitVec ∧ RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (roundsC.pre x t.noMem ∗ R))
    | .rem _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (roundsC.pre x t.noMem ∗ R))
    | .unr _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (roundsC.pre x t.noMem ∗ R))
    | .done => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (roundsC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => x.n.toNat + 3
    | .rem j => fun _ => x.n.toNat % 8 - j + x.n.toNat / 8 + 2
    | .unr q => fun _ => x.n.toNat / 8 - q + 1
    | .done => fun _ => 0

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

/-- The region of the entry: no round when `n = 0`; else the count split into the rounds left over and
the turns of eight, and into the first loop, `.rem 0`, or, with no round left over, the second,
`.unr 0`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (roundsC.Outcome 0 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hn, hh⟩, _, hrs⟩ := hpre
  have hnn : s.regs.rdi.toBitVec.toNat = x.n.toNat := by rw [hn]; rfl
  -- the count's split, `and` and `shr`, as numbers
  have hlo : (s.regs.rdi.toBitVec &&& 7#64).toNat = x.n.toNat % 8 := by rw [and7, hnn]
  have hhi : (s.regs.rdi.toBitVec >>> 3).toNat = x.n.toNat / 8 := by rw [shr3, hnn]
  xrun hk
  · -- `n = 0`: no round, the argument returned
    have hz : s.regs.rdi.toBitVec = 0#64 := by assumption
    have h0 : x.n.toNat = 0 := by rw [← hnn, hz]; rfl
    xcut .done
    · refine ⟨hsp, hsaved, hdf, hkept, ?_, hrs⟩
      rw [hash_rounds_eq, h0]
      exact hh
    · exact hm
    · omega
  · -- rounds left over: into their loop, none done yet
    have hlo0 : (s.regs.rdi.toBitVec &&& 7#64 == 0#64) = false := by assumption
    have hr : x.n.toNat % 8 ≠ 0 := by
      intro h0
      have : s.regs.rdi.toBitVec &&& 7#64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hlo, h0]; rfl)
      simp [this] at hlo0
    xcut (.rem 0)
    · refine ⟨hsp, hsaved, hdf, hkept, by omega, by omega, hhi, hh, trivial, trivial, hrs⟩
    · exact hm
    · have := Nat.mod_add_div x.n.toNat 8
      omega
  · -- no round left over and no turn of eight: `n = 0`, which the first test ruled out
    have hne : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    have hlo0 : s.regs.rdi.toBitVec &&& 7#64 = 0#64 := by assumption
    have hhi0 : s.regs.rdi.toBitVec >>> 3 = 0#64 := by assumption
    have hr : x.n.toNat % 8 = 0 := by rw [← hlo, hlo0]; rfl
    have hq : x.n.toNat / 8 = 0 := by rw [← hhi, hhi0]; rfl
    have h0 : x.n.toNat ≠ 0 := by
      intro h0
      have : s.regs.rdi.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hnn, h0]; rfl)
      simp [this] at hne
    exfalso
    have := Nat.mod_add_div x.n.toNat 8
    omega
  · -- no round left over: into the turns of eight, none done yet
    have hlo0 : s.regs.rdi.toBitVec &&& 7#64 = 0#64 := by assumption
    have hhi0 : (s.regs.rdi.toBitVec >>> 3 == 0#64) = false := by assumption
    have hr : x.n.toNat % 8 = 0 := by rw [← hlo, hlo0]; rfl
    have hq : x.n.toNat / 8 ≠ 0 := by
      intro h0
      have : s.regs.rdi.toBitVec >>> 3 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hhi, h0]; rfl)
      simp [this] at hhi0
    xcut (.unr 0)
    · refine ⟨hsp, hsaved, hdf, hkept, by omega, by omega, ?_, trivial, trivial, hrs⟩
      rw [show 8 * 0 + x.n.toNat % 8 = 0 by omega]
      exact hh
    · exact hm
    · have := Nat.mod_add_div x.n.toNat 8
      omega

/-- The region of the first loop's head with `j` of the rounds left over done: one round, then back to
the head with `j + 1` done, or, the last of them done, the second test: into the turns of eight,
`.unr 0`, or, with none, the return. -/
theorem r_rem {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) :
    (cuts x R ra t).Region (roundsC.Outcome 0 x R ra t) (.rem j) := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hj, hdx, hdi, hax, hr8, hr9, hrs⟩ := hpre
  -- the round, as the code computes it: `round` repeated `j + 1` times
  have hround : s.regs.rax.toBitVec <<< 5 - s.regs.rax.toBitVec + 7#64 =
      (Nat.repeat round (j + 1) x.h).toBitVec := by
    rw [hax]
    exact (round_toBitVec _).symm
  xrun hk
  · -- rounds left over still to go: back to the head with `j + 1` done
    have hne : (s.regs.rdx.toBitVec - 1#64 == 0#64) = false := by assumption
    have h1 : s.regs.rdx.toBitVec - 1#64 ≠ 0#64 := by simpa using hne
    xcut (.rem (j + 1))
    · refine ⟨hsp, hsaved, hdf, hkept, by bv_omega, by bv_omega, hdi, hround, hr8, hr9, hrs⟩
    · exact hm
    · omega
  · -- the last round left over, and no turn of eight (`n < 8`): hiss's value
    have hz : s.regs.rdx.toBitVec - 1#64 = 0#64 := by assumption
    have hdi0 : s.regs.rdi.toBitVec = 0#64 := by assumption
    have hlast : j + 1 = x.n.toNat % 8 := by bv_omega
    have hq : x.n.toNat / 8 = 0 := by rw [← hdi, hdi0]; rfl
    xcut .done
    · refine ⟨hsp, hsaved, hdf, hkept, ?_, hrs⟩
      rw [hround, ← rounds_all, hlast, hq, Nat.mul_zero, Nat.zero_add]
    · exact hm
    · omega
  · -- the last round left over: into the turns of eight, none done yet
    have hz : s.regs.rdx.toBitVec - 1#64 = 0#64 := by assumption
    have hdi0 : (s.regs.rdi.toBitVec == 0#64) = false := by assumption
    have hlast : j + 1 = x.n.toNat % 8 := by bv_omega
    have hq : x.n.toNat / 8 ≠ 0 := by
      intro h0
      have : s.regs.rdi.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hdi, h0]; rfl)
      simp [this] at hdi0
    xcut (.unr 0)
    · refine ⟨hsp, hsaved, hdf, hkept, by omega, by omega, ?_, hr8, hr9, hrs⟩
      rw [hround, hlast, Nat.zero_add]
    · exact hm
    · omega

/-- The region of the second loop's head with `q` turns of eight done: one turn, then back to the head
with `q + 1` done, or, the last turn done, the return of hiss's value. -/
theorem r_unr {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (q : Nat) :
    (cuts x R ra t).Region (roundsC.Outcome 0 x R ra t) (.unr q) := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hq, hdi, hax, hr8, hr9, hrs⟩ := hpre
  -- the turn's new `rax`, as the code computes it, `r8 + rax * r9`, is eight rounds more: rewritten into
  -- the state before `xcut`, as `fnv1a` rewrites its product
  have hstep : s.regs.r8.toBitVec + s.regs.rax.toBitVec * s.regs.r9.toBitVec =
      (Nat.repeat round (8 * (q + 1) + x.n.toNat % 8) x.h).toBitVec := by
    rw [hr8, hr9, hax, ← round8_toBitVec, rounds_turn]
  xrun hk
  · -- turns still to go: back to the head with `q + 1` done
    have hne : (s.regs.rdi.toBitVec - 1#64 == 0#64) = false := by assumption
    have h1 : s.regs.rdi.toBitVec - 1#64 ≠ 0#64 := by simpa using hne
    rw [hstep]
    xcut (.unr (q + 1))
    · refine ⟨hsp, hsaved, hdf, hkept, by bv_omega, by bv_omega, rfl, hr8, hr9, hrs⟩
    · exact hm
    · omega
  · -- the last turn: every round done, hiss's value
    have hz : s.regs.rdi.toBitVec - 1#64 = 0#64 := by assumption
    have hlast : q + 1 = x.n.toNat / 8 := by bv_omega
    rw [hstep]
    xcut .done
    · refine ⟨hsp, hsaved, hdf, hkept, ?_, hrs⟩
      rw [hlast, rounds_all]
    · exact hm
    · omega

/-- The region of the return: `ret` with hiss's value in `rax`. -/
theorem r_done {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (roundsC.Outcome 0 x R ra t) .done := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hax, hrs⟩ := hpre
  xrun hk
  xend
  refine rounds_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hax ?_
  rw [hsp, roundsC_pre] at hm; xsep hm

/-- **The emitted `hash_rounds` meets its contract** on every host that holds its code, at every
placement `k`. -/
theorem hash_rounds_meets_code {k : Nat} (hk : XInfixAt code k) :
    roundsC.Meets 0 (Kraken.Labels.label! "gg_hash_rounds_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun
      | .entry => r_entry hk x R ra t | .rem j => r_rem hk x R ra t j | .unr q => r_unr hk x R ra t q
      | .done => r_done hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

end GooseAsm.HashRounds
