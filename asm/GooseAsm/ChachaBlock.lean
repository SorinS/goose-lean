import X86WP.Loop.Tactic
import X86WP.Rules.Window
import GooseAsm.QuarterRound
import GooseAsm.Gen

/-!
# `chacha_block`: ChaCha20's block function, as goose-goose B2.5 ships it

The specification side of `text/chacha20/chacha20.goose`'s `chacha_block(state: u32[16]&, out:
u32[16]&)`, the function goose-goose B2.5 ships by default with its loop in assembly
(`text/chacha20/chacha_block.asm`, 175 instructions). hiss translates it to `Spec.Chacha20.chacha_block
state out : Hiss.Res (Array UInt32 × Array UInt32)`: `x` a copy of `state`, a `for` of ten trips over
the eight quarter rounds of a double round (four columns, four diagonals), each a `quarter_round` in
`Res`, then a `for` of sixteen trips, `out[i] = add32(x[i], state[i])`, and both references returned
(`state` unchanged: hiss returns every `&` parameter, though the function only reads it).

`chacha_block_ok`: for a state and an out of sixteen words each, hiss's function succeeds with
`(state, fin (Nat.repeat dr 10 state) state out 16)`: `dr` is a double round on the array, eight
`after`s (`QuarterRound.after`, the four words a quarter round writes back), and `fin` the final loop's
`out`, each word `x[i]! + state[i]!` (`add32`). The proof is the template's: each loop body as `yield <$>`
of a step (`dround`, `trip2`), `Std.Legacy.Range.forIn_eq_forIn_range'` and `List.forIn_yield_eq_foldlM`
make them folds in `Res`, and induction gives each fold's value (`foldlM_dr`, `foldlM_fin`).

For the code's side: `after_get` gives `after`'s word at any index (a quarter round's four words at its
indices, the others unchanged), `dr_words` a double round's sixteen words as quarter rounds of
quarter rounds of the words it starts with, and `qr_code` a quarter round's four words as the code
computes them, in X86WP's operand order (as `QuarterRound`'s steps), which is how goose-goose's double
round, the loop's body, computes each of its eight.

**The code**, `text/chacha20/chacha_block.asm` (175 instructions): six `push`es of callee-saved
registers and `sub rsp, 56`, a 104-byte frame below the return cell; the two pointers stored to slots
(`[rsp+24]`, `[rsp+32]`); the state's sixteen words loaded into fifteen registers and one slot (word 11
at `[rsp+8]`); the trip count 10 in a slot (`[rsp+16]`). At `.L1` the double round, eight quarter rounds
of twelve instructions each, word 2 spilled to `[rsp+40]` and word 11 shuttled through `r8`; `dec qword
[rsp+16]` and `jne .L1`. After the loop, each word of out is the state's word (reloaded through its
slot pointer) added to the round's, stored; at `.Lret`, `add rsp, 56`, six `pop`s and `ret`.

**The contract** is the audit's shape for two arrays by reference, both of which hiss returns: `pre` the
state's and out's bytes read-write at `rdi` and `rsi`, `args` sixteen words each, `acc` both writable,
`post` each array's part of hiss's value (`v.1`, `v.2`; the state's is the state, by
`chacha_block_ok`), `res` the success, `ends` `False`: the code has no panic (its indices are
constants). The reservation is 104, the frame.

**The proof** cuts the function at its entry, the loop's head (`Cut.loop i`, `i` double rounds done)
and `.Lret` (`Cut.done`). At `.loop i`: the sixteen words, the fifteen registers' low halves and the
slot, are those of `Nat.repeat dr i state`; the counter slot holds `10 - i`; the frame holds the saved
registers, the pointers and the return address, each at an offset of the cut's own `rsp`; the measure is
the trips to go. The loop's region steps the double round a quarter round at a time (`xstep`) and makes
the registers it computed variables (`xgen`, `GooseAsm.Gen`), each with a fact derived at once, its low
half as hiss's word (`qr_code`), and the big equation cleared, so that no step sees a term larger than a
quarter round's. At the back edge, `dr_words` names the sixteen words of `dr`, and `xcut` re-establishes
the head with `i + 1`. The last trip falls into the stores to out: each store's bytes are rewritten
into `Words.bytes` of the array with that word set (`bytes_set_off`) before the next, since X86WP's
normal form for the length of a `replaceWindow` repeats the inner list's length, which doubled over
sixteen nested stores (2^16 copies: the run that tried took minutes and gigabytes). `.done` holds out as
`fin`, and its region pops the saved registers and returns (`block_ret`).
-/

open GooseAsm.QuarterRound
open GooseAsm.Spec.Chacha20

namespace GooseAsm.ChachaBlock

/-- A quarter round keeps the size. -/
theorem size_after (x : Array UInt32) (ia ib ic id : Nat) : (after x ia ib ic id).size = x.size := by
  simp [after]

/-- A double round: four column rounds, four diagonal rounds, as hiss's loop body calls them. -/
def dr (x : Array UInt32) : Array UInt32 :=
  after (after (after (after (after (after (after (after x 0 4 8 12) 1 5 9 13) 2 6 10 14) 3 7 11 15)
    0 5 10 15) 1 6 11 12) 2 7 8 13) 3 4 9 14

/-- A double round keeps the size. -/
@[simp] theorem size_dr (x : Array UInt32) : (dr x).size = x.size := by
  simp [dr, size_after]

/-- hiss's `quarter_round` at four literal indices below 16, on sixteen words: `after`. -/
theorem qr_lit (x : Array UInt32) (hx : x.size = 16) (a b c d : Nat) (ha : a < 16) (hb : b < 16)
    (hc : c < 16) (hd : d < 16) :
    quarter_round x (OfNat.ofNat a) (OfNat.ofNat b) (OfNat.ofNat c) (OfNat.ofNat d) =
      .ok (after x a b c d) := by
  have e : ∀ n : Nat, n < 16 → (Int64.ofNat n).toInt = n := fun n hn =>
    Int64.toInt_ofNat_of_lt (by omega)
  show quarter_round x (Int64.ofNat a) (Int64.ofNat b) (Int64.ofNat c) (Int64.ofNat d) = _
  rw [quarter_round_ok _ _ _ _ _ (by rw [e a ha]; omega) (by rw [e b hb]; omega)
    (by rw [e c hc]; omega) (by rw [e d hd]; omega)]
  rw [e a ha, e b hb, e c hc, e d hd]
  rfl

/-- hiss's loop body, the eight quarter rounds bound in `Res`. -/
def dround (s : Array UInt32) : Hiss.Res (Array UInt32) := do
  let h1 ← quarter_round s 0 4 8 12
  let h2 ← quarter_round h1 1 5 9 13
  let h3 ← quarter_round h2 2 6 10 14
  let h4 ← quarter_round h3 3 7 11 15
  let h5 ← quarter_round h4 0 5 10 15
  let h6 ← quarter_round h5 1 6 11 12
  let h7 ← quarter_round h6 2 7 8 13
  quarter_round h7 3 4 9 14

/-- The loop body on sixteen words: a double round. -/
theorem dround_ok (s : Array UInt32) (hs : s.size = 16) : dround s = .ok (dr s) := by
  unfold dround
  rw [qr_lit _ hs 0 4 8 12 (by decide) (by decide) (by decide) (by decide)]
  simp only [Hiss.bind_ok]
  rw [qr_lit _ (by simp [size_after, hs]) 1 5 9 13 (by decide) (by decide) (by decide) (by decide)]
  simp only [Hiss.bind_ok]
  rw [qr_lit _ (by simp [size_after, hs]) 2 6 10 14 (by decide) (by decide) (by decide) (by decide)]
  simp only [Hiss.bind_ok]
  rw [qr_lit _ (by simp [size_after, hs]) 3 7 11 15 (by decide) (by decide) (by decide) (by decide)]
  simp only [Hiss.bind_ok]
  rw [qr_lit _ (by simp [size_after, hs]) 0 5 10 15 (by decide) (by decide) (by decide) (by decide)]
  simp only [Hiss.bind_ok]
  rw [qr_lit _ (by simp [size_after, hs]) 1 6 11 12 (by decide) (by decide) (by decide) (by decide)]
  simp only [Hiss.bind_ok]
  rw [qr_lit _ (by simp [size_after, hs]) 2 7 8 13 (by decide) (by decide) (by decide) (by decide)]
  simp only [Hiss.bind_ok]
  rw [qr_lit _ (by simp [size_after, hs]) 3 4 9 14 (by decide) (by decide) (by decide) (by decide)]
  rfl

/-- The final loop's trip `j`: `out[j] = x[j] + state[j]`. -/
def trip2 (x state : Array UInt32) (o : Array UInt32) (j : Nat) : Hiss.Res (Array UInt32) := do
  let a ← Hiss.get x (0 + Int64.ofNat j)
  let b ← Hiss.get state (0 + Int64.ofNat j)
  Hiss.set o (0 + Int64.ofNat j) (add32 a b)

/-- `out` after `k` trips of the final loop. -/
def fin (x state o : Array UInt32) : Nat → Array UInt32
  | 0 => o
  | k + 1 => (fin x state o k).setIfInBounds k (add32 x[k]! state[k]!)

/-- The final loop keeps out's size. -/
@[simp] theorem size_fin (x state o : Array UInt32) (k : Nat) : (fin x state o k).size = o.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fin, ih]

/-- hiss's index of trip `j`, `0 + Int64.ofNat j`, is `j` below `2 ^ 63`. -/
theorem idx_toInt {j : Nat} (h : j < 2 ^ 63) : (0 + Int64.ofNat j).toInt = j := by
  rw [Int64.zero_add, Int64.toInt_ofNat_of_lt h]

/-- A trip of the final loop within the three arrays: `fin` one trip further. -/
theorem trip2_ok {x state o : Array UInt32} {k : Nat} (hx : k < x.size) (hs : k < state.size)
    (ho : k < o.size) (h63 : k < 2 ^ 63) : trip2 x state (fin x state o k) k = .ok (fin x state o (k + 1)) := by
  have hi := idx_toInt (j := k) h63
  have h0 : 0 ≤ (0 + Int64.ofNat k).toInt := by omega
  have hn : (0 + Int64.ofNat k).toInt.toNat = k := by omega
  unfold trip2
  rw [Hiss.get_of_bounds _ _ h0 (by rw [hn]; exact hx), Hiss.get_of_bounds _ _ h0 (by rw [hn]; exact hs)]
  simp only [Hiss.bind_ok]
  rw [Hiss.set_of_bounds _ _ _ h0 (by rw [hn]; simpa using ho)]
  have hk : k < (fin x state o k).size := by simpa using ho
  simp only [hn, fin, Array.setIfInBounds, dite_eq_left hk, getElem!_pos x k hx, getElem!_pos state k hs]

/-- `k` trips of the final loop: `fin` after `k`. -/
theorem foldlM_fin {x state o : Array UInt32} {k : Nat} (hx : k ≤ x.size) (hs : k ≤ state.size)
    (ho : k ≤ o.size) (h63 : k ≤ 2 ^ 63) :
    (List.range' 0 k).foldlM (trip2 x state) o = .ok (fin x state o k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_concat, List.foldlM_append, ih (by omega) (by omega) (by omega) (by omega)]
    simp only [Hiss.bind_ok, List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul]
    rw [trip2_ok (by omega) (by omega) (by omega) (by omega)]
    rfl

/-- Double rounds keep the size. -/
theorem size_repeat_dr (s : Array UInt32) (k : Nat) : (Nat.repeat dr k s).size = s.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Nat.repeat, size_dr, ih]

/-- `k` trips of the first loop, on sixteen words: `k` double rounds. -/
theorem foldlM_dr {s : Array UInt32} (hs : s.size = 16) (k : Nat) :
    (List.range' 0 k).foldlM (fun s _ => dround s) s = .ok (Nat.repeat dr k s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_concat, List.foldlM_append, ih]
    simp only [Hiss.bind_ok, List.foldlM_cons, List.foldlM_nil]
    rw [dround_ok _ (by rw [size_repeat_dr, hs])]
    simp only [Hiss.bind_ok, Nat.repeat]
    rfl

/-- hiss's trip count of `0..n` for a literal `n` below `2 ^ 63`: `n`. -/
theorem rangeCount_lit (n : Nat) (h : n < 2 ^ 63) : Hiss.rangeCount 0 (OfNat.ofNat n) = n := by
  show Hiss.rangeCount 0 (Int64.ofNat n) = n
  unfold Hiss.rangeCount
  rw [Int64.toInt_ofNat_of_lt h]
  simp only [Int64.toInt_zero]
  split <;> omega

/-- **hiss's `chacha_block`** on a state and an out of 16 words: the state given back, and out the
words of ten double rounds plus the state's. -/
theorem chacha_block_ok (state out : Array UInt32) (hs : state.size = 16) (ho : out.size = 16) :
    chacha_block state out = .ok (state, fin (Nat.repeat dr 10 state) state out 16) := by
  have h1 : (fun (_h0 : Nat) (__s : Array UInt32) => (do
        let _h1 ← quarter_round __s 0 4 8 12
        let _h2 ← quarter_round _h1 1 5 9 13
        let _h3 ← quarter_round _h2 2 6 10 14
        let _h4 ← quarter_round _h3 3 7 11 15
        let _h5 ← quarter_round _h4 0 5 10 15
        let _h6 ← quarter_round _h5 1 6 11 12
        let _h7 ← quarter_round _h6 2 7 8 13
        let _h8 ← quarter_round _h7 3 4 9 14
        pure (ForInStep.yield _h8) : Hiss.Res (ForInStep (Array UInt32)))) =
      fun a b => (fun c => ForInStep.yield ((fun _ _ c => c) a b c)) <$> dround b := by
    funext a b
    simp only [dround, map_bind]
    rfl
  have h2 : ∀ x : Array UInt32, (fun (_h9 : Nat) (__s_1 : Array UInt32) => (do
        let __do_lift ← Hiss.get x (0 + Int64.ofNat _h9)
        let __do_lift_1 ← Hiss.get state (0 + Int64.ofNat _h9)
        let __do_lift ← Hiss.set __s_1 (0 + Int64.ofNat _h9) (add32 __do_lift __do_lift_1)
        pure (ForInStep.yield __do_lift) : Hiss.Res (ForInStep (Array UInt32)))) =
      fun a b => (fun c => ForInStep.yield ((fun _ _ c => c) a b c)) <$> trip2 x state b a := by
    intro x
    funext a b
    simp only [trip2, map_bind]
    rfl
  unfold chacha_block
  dsimp only
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [h1, List.forIn_yield_eq_foldlM]
  have hsz : ∀ n : Nat, n < 2 ^ 63 → [:Hiss.rangeCount 0 (OfNat.ofNat n)].size = n := by
    intro n hn
    simp only [Std.Legacy.Range.size, rangeCount_lit n hn]
    omega
  rw [hsz 10 (by decide), hsz 16 (by decide)]
  simp only [id_map', foldlM_dr hs 10, Hiss.bind_ok]
  rw [h2, List.forIn_yield_eq_foldlM]
  simp only [id_map']
  rw [foldlM_fin (by rw [size_repeat_dr, hs]; decide) (by rw [hs]; decide) (by rw [ho]; decide) (by decide)]
  rfl


/-- **A quarter round's four words as the code computes them**, from the four it reads, each step in
X86WP's operand order (source + destination for `add`, destination ^ source for `xor`, `rotateLeft` for
`rol`), the forms `xstep` leaves for goose-goose's quarter rounds. -/
theorem qr_code (a b c d : UInt32) :
    let A := a.toBitVec; let B := b.toBitVec; let C := c.toBitVec; let D := d.toBitVec
    let d1 := (D ^^^ (B + A)).rotateLeft 16
    let c1 := d1 + C
    let b1 := (B ^^^ c1).rotateLeft 12
    let a2 := b1 + (B + A)
    let d2 := (d1 ^^^ a2).rotateLeft 8
    let c2 := d2 + c1
    (qr a b c d).1.toBitVec = a2 ∧ (qr a b c d).2.1.toBitVec = (b1 ^^^ c2).rotateLeft 7 ∧
      (qr a b c d).2.2.1.toBitVec = c2 ∧ (qr a b c d).2.2.2.toBitVec = d2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [qr, qr_step_rot, qr_b12_rot, qr_d8_rot, qr_b7_rot, add32_rot]

/-- A word set, read back. -/
theorem get!_set_self (x : Array UInt32) (i : Nat) (v : UInt32) (h : i < x.size) :
    (x.setIfInBounds i v)[i]! = v := by
  rw [getElem!_pos (x.setIfInBounds i v) i (by simpa using h)]
  simp

/-- A word set, another read. -/
theorem get!_set_ne (x : Array UInt32) (i j : Nat) (v : UInt32) (h : i ≠ j) :
    (x.setIfInBounds i v)[j]! = x[j]! := by
  by_cases hj : j < x.size
  · rw [getElem!_pos (x.setIfInBounds i v) j (by simpa using hj), getElem!_pos x j hj,
      Array.getElem_setIfInBounds_ne hj h]
  · rw [getElem!_neg (x.setIfInBounds i v) j (by simpa using hj), getElem!_neg x j hj]

/-- `after`'s words at its four indices, distinct and in bounds, and elsewhere. -/
theorem after_get (x : Array UInt32) (a b c d : Nat) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a < x.size) (hb : b < x.size) (hc : c < x.size) (hd : d < x.size) (j : Nat) :
    (after x a b c d)[j]! =
      if j = a then (qr x[a]! x[b]! x[c]! x[d]!).1
      else if j = b then (qr x[a]! x[b]! x[c]! x[d]!).2.1
      else if j = c then (qr x[a]! x[b]! x[c]! x[d]!).2.2.1
      else if j = d then (qr x[a]! x[b]! x[c]! x[d]!).2.2.2
      else x[j]! := by
  unfold after
  dsimp only
  by_cases h4 : j = d
  · subst h4
    rw [get!_set_self _ _ _ (by simpa using hd)]
    simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
  · rw [get!_set_ne _ _ _ _ (Ne.symm h4)]
    by_cases h3 : j = c
    · subst h3; rw [get!_set_self _ _ _ (by simpa using hc)]; simp [Ne.symm hac, Ne.symm hbc]
    · rw [get!_set_ne _ _ _ _ (Ne.symm h3)]
      by_cases h2 : j = b
      · subst h2; rw [get!_set_self _ _ _ (by simpa using hb)]; simp [Ne.symm hab]
      · rw [get!_set_ne _ _ _ _ (Ne.symm h2)]
        by_cases h1 : j = a
        · subst h1; rw [get!_set_self _ _ _ ha]; simp
        · rw [get!_set_ne _ _ _ _ (Ne.symm h1)]; simp [h1, h2, h3, h4]


/-! ## A double round's sixteen words -/

theorem after_get16 (y : Array UInt32) (hy : y.size = 16) (a b c d : Nat)
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16) (j : Nat) :
    (after y a b c d)[j]! =
      if j = a then (qr y[a]! y[b]! y[c]! y[d]!).1
      else if j = b then (qr y[a]! y[b]! y[c]! y[d]!).2.1
      else if j = c then (qr y[a]! y[b]! y[c]! y[d]!).2.2.1
      else if j = d then (qr y[a]! y[b]! y[c]! y[d]!).2.2.2
      else y[j]! := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact after_get y a b c d h1 h2 h3 h4 h5 h6 (by omega) (by omega) (by omega) (by omega) j

/-- The sixteen words of a double round, from the sixteen it starts with: four column rounds, then
four diagonal rounds of their words. -/
theorem dr_words (w : Array UInt32) (hw : w.size = 16) :
    let c1 := qr w[0]! w[4]! w[8]! w[12]!
    let c2 := qr w[1]! w[5]! w[9]! w[13]!
    let c3 := qr w[2]! w[6]! w[10]! w[14]!
    let c4 := qr w[3]! w[7]! w[11]! w[15]!
    let d1 := qr c1.1 c2.2.1 c3.2.2.1 c4.2.2.2
    let d2 := qr c2.1 c3.2.1 c4.2.2.1 c1.2.2.2
    let d3 := qr c3.1 c4.2.1 c1.2.2.1 c2.2.2.2
    let d4 := qr c4.1 c1.2.1 c2.2.2.1 c3.2.2.2
    (dr w)[0]! = d1.1 ∧ (dr w)[1]! = d2.1 ∧ (dr w)[2]! = d3.1 ∧ (dr w)[3]! = d4.1 ∧
    (dr w)[4]! = d4.2.1 ∧ (dr w)[5]! = d1.2.1 ∧ (dr w)[6]! = d2.2.1 ∧ (dr w)[7]! = d3.2.1 ∧
    (dr w)[8]! = d3.2.2.1 ∧ (dr w)[9]! = d4.2.2.1 ∧ (dr w)[10]! = d1.2.2.1 ∧ (dr w)[11]! = d2.2.2.1 ∧
    (dr w)[12]! = d2.2.2.2 ∧ (dr w)[13]! = d3.2.2.2 ∧ (dr w)[14]! = d4.2.2.2 ∧ (dr w)[15]! = d1.2.2.2 := by
  have s1 : (after w 0 4 8 12).size = 16 := by simp [size_after, hw]
  have s2 : (after (after w 0 4 8 12) 1 5 9 13).size = 16 := by simp [size_after, hw]
  have s3 : (after (after (after w 0 4 8 12) 1 5 9 13) 2 6 10 14).size = 16 := by simp [size_after, hw]
  have s4 : (after (after (after (after w 0 4 8 12) 1 5 9 13) 2 6 10 14) 3 7 11 15).size = 16 := by
    simp [size_after, hw]
  have s5 : (after (after (after (after (after w 0 4 8 12) 1 5 9 13) 2 6 10 14) 3 7 11 15) 0 5 10 15).size = 16 := by
    simp [size_after, hw]
  have s6 : (after (after (after (after (after (after w 0 4 8 12) 1 5 9 13) 2 6 10 14) 3 7 11 15) 0 5 10 15)
      1 6 11 12).size = 16 := by simp [size_after, hw]
  have s7 : (after (after (after (after (after (after (after w 0 4 8 12) 1 5 9 13) 2 6 10 14) 3 7 11 15)
      0 5 10 15) 1 6 11 12) 2 7 8 13).size = 16 := by simp [size_after, hw]
  simp only [dr, after_get16 _ s7 3 4 9 14 (by decide), after_get16 _ s6 2 7 8 13 (by decide),
    after_get16 _ s5 1 6 11 12 (by decide), after_get16 _ s4 0 5 10 15 (by decide),
    after_get16 _ s3 3 7 11 15 (by decide), after_get16 _ s2 2 6 10 14 (by decide),
    after_get16 _ s1 1 5 9 13 (by decide), after_get16 _ hw 0 4 8 12 (by decide), ↓reduceIte,
    Nat.reduceEqDiff]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial⟩



/-! ## The code -/

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

/-- The code the proof is about: chacha_block.asm, read with the other files of text/chacha20 by
`QuarterRound`'s `asm_text_nasm_open` (the files goose-goose emitted for one source, one MANIFEST). -/
abbrev code : Program := QuarterRound.text.fn.chacha_block

-- The same code as its three blocks, at `gg_chacha_block_1`, `.L1` and `.Lret`; `blocks.code_eq` shows
-- they are the file's program.
asm_blocks blocks of QuarterRound.text.fn.chacha_block

/-- The ghost values of a call: the two arrays' elements, hiss's `Array UInt32`s. -/
structure Args where
  state : Array UInt32
  out : Array UInt32

variable [XHost]

/-- **`chacha_block`'s contract**: the state's and out's 64 bytes each, read-write at the pointers in
`rdi` and `rsi` and writable, apart from each other and from the caller's frame; sixteen words each, as
their types give them. It returns, with each array holding its part of what hiss's `chacha_block`
succeeds with: the state as it was, out the block's keystream words. No other outcome. -/
def blockC : Contract Args where
  pre x t := (t.regs.rdi.toBitVec ↦ₛ Words.bytes x.state) ∗ (t.regs.rsi.toBitVec ↦ₛ Words.bytes x.out)
  args x _ := x.state.size = 16 ∧ x.out.size = 16
  post x t _ := (∃∗ v, ⌜Spec.Chacha20.chacha_block x.state x.out = .ok v⌝ ∗ (t.regs.rdi.toBitVec ↦ₛ Words.bytes v.1)) ∗
    (∃∗ v, ⌜Spec.Chacha20.chacha_block x.state x.out = .ok v⌝ ∗ (t.regs.rsi.toBitVec ↦ₛ Words.bytes v.2))
  res x _ _ := ∃ v, Spec.Chacha20.chacha_block x.state x.out = .ok v
  acc _ t := WrOK t.regs.rdi.toBitVec 64 ∧ WrOK t.regs.rsi.toBitVec 64

/-- The cuts: the entry, the loop's head with `i` double rounds done, and `.Lret`. -/
inductive Cut | entry | loop (i : Nat) | done

/-- The cut table (the module's doc says what each cut holds). -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_chacha_block_1" | .loop _ => "gg_chacha_block_1.L1" | .done => "gg_chacha_block_1.Lret"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ blockC.args x s ∧ blockC.acc x s ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ WrOK (s.regs.rsp.toBitVec - 104#64) 104
    | .loop i => fun s =>
        let w := Nat.repeat dr i x.state
        s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.df = false ∧ Kept t s ∧
        i < 10 ∧ x.state.size = 16 ∧ x.out.size = 16 ∧
        s.regs.rdx.toBitVec.setWidth 32 = w[0]!.toBitVec ∧ s.regs.rsi.toBitVec.setWidth 32 = w[1]!.toBitVec ∧
        s.regs.r8.toBitVec.setWidth 32 = w[2]!.toBitVec ∧ s.regs.r9.toBitVec.setWidth 32 = w[3]!.toBitVec ∧
        s.regs.r10.toBitVec.setWidth 32 = w[4]!.toBitVec ∧ s.regs.r11.toBitVec.setWidth 32 = w[5]!.toBitVec ∧
        s.regs.rcx.toBitVec.setWidth 32 = w[6]!.toBitVec ∧ s.regs.rax.toBitVec.setWidth 32 = w[7]!.toBitVec ∧
        s.regs.r14.toBitVec.setWidth 32 = w[8]!.toBitVec ∧ s.regs.r15.toBitVec.setWidth 32 = w[9]!.toBitVec ∧
        s.regs.rbp.toBitVec.setWidth 32 = w[10]!.toBitVec ∧ s.regs.rbx.toBitVec.setWidth 32 = w[12]!.toBitVec ∧
        s.regs.r12.toBitVec.setWidth 32 = w[13]!.toBitVec ∧ s.regs.r13.toBitVec.setWidth 32 = w[14]!.toBitVec ∧
        s.regs.rdi.toBitVec.setWidth 32 = w[15]!.toBitVec ∧
        WrOK s.regs.rsp.toBitVec 104 ∧ WrOK t.regs.rdi.toBitVec 64 ∧ WrOK t.regs.rsi.toBitVec 64 ∧
        RdOK t.regs.rsp.toBitVec 8
    | .done => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 104#64 ∧ s.df = false ∧ Kept t s ∧
        x.state.size = 16 ∧ x.out.size = 16 ∧ WrOK s.regs.rsp.toBitVec 104 ∧ RdOK t.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 104#64) 104 ∗ (blockC.pre x t.noMem ∗ R))
    | .loop i => fun s =>
        let r := s.regs.rsp.toBitVec
        let w := Nat.repeat dr i x.state
        SepProp.Satisfies (((r + 16#64) ↦₆₄ BitVec.ofNat 64 (10 - i)) ∗ ((r + 8#64) ↦₃₂ w[11]!.toBitVec) ∗
          memRegion (r + 12#64) 4 ∗ ((r + 32#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((r + 24#64) ↦₆₄ t.regs.rdi.toBitVec) ∗
          ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.r15.toBitVec) ∗
          ((r + 72#64) ↦₆₄ t.regs.r14.toBitVec) ∗ ((r + 80#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          ((r + 88#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((r + 104#64) ↦₆₄ ra.toBitVec) ∗
          memRegion (r + 48#64) 8 ∗ memRegion (r + 40#64) 8 ∗ memRegion r 8 ∗
          ((t.regs.rdi.toBitVec ↦ₛ Words.bytes x.state) ∗ (t.regs.rsi.toBitVec ↦ₛ Words.bytes x.out)) ∗ R)
    | .done => fun s =>
        let r := s.regs.rsp.toBitVec
        SepProp.Satisfies (memRegion r 8 ∗ memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8 ∗
          memRegion (r + 24#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 40#64) 8 ∗ memRegion (r + 48#64) 8 ∗
          ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.r15.toBitVec) ∗
          ((r + 72#64) ↦₆₄ t.regs.r14.toBitVec) ∗ ((r + 80#64) ↦₆₄ t.regs.r13.toBitVec) ∗
          ((r + 88#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((r + 104#64) ↦₆₄ ra.toBitVec) ∗
          ((t.regs.rdi.toBitVec ↦ₛ Words.bytes x.state) ∗
            (t.regs.rsi.toBitVec ↦ₛ Words.bytes (fin (Nat.repeat dr 10 x.state) x.state x.out 16))) ∗ R)
  meas
    | .entry => fun _ => 100
    | .loop i => fun _ => 10 - i + 1
    | .done => fun _ => 0


omit [XHost] in
/-- A 32-bit cell is a 4-byte region. -/
theorem pointsTo32_memRegion (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (bytesW .W32 v)
  rw [← ptsW_eq] at h; simp only [bytesW_length, Width.bytes] at h; exact h

omit [XHost] in
/-- An 8-byte slot as its two 4-byte halves (a 32-bit spill and the bytes above it). -/
theorem split8 (r : BitVec 64) (o : Nat) (_ho : o + 8 < 2 ^ 64) :
    memRegion (r + BitVec.ofNat 64 o) 8 = memRegion (r + BitVec.ofNat 64 o) 4 ∗ memRegion (r + BitVec.ofNat 64 (o + 4)) 4 := by
  rw [show (8 : Nat) = 4 + 4 from rfl, memRegion_split _ 4 4 (by decide)]
  congr 2
  bv_omega

omit [XHost] in
/-- The low half of a register `xgen` named, from its equation: the 32-bit value written. -/
theorem low32 {v : BitVec 64} {e : BitVec 32} (h : BitVec.setWidth 64 e = v) : e = BitVec.setWidth 32 v := by
  rw [← h, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

omit [XHost] in
/-- `dec` of the trip count slot, a trip left: the count with one trip more done. -/
theorem counter_step {i : Nat} (hi : i + 1 < 10) :
    BitVec.ofNat 64 (10 - i) - 1#64 = BitVec.ofNat 64 (10 - (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega


omit [XHost] in
/-- A 32-bit store at a literal offset `off = 4 * i` of an array's bytes: the array with element `i`
set to the stored bits. -/
theorem bytes_set_off (a : Array UInt32) (i off : Nat) (hoff : off = 4 * i) (h : i < a.size) (e : BitVec 32) :
    replaceWindow (Words.bytes a) off 4 (bytesW .W32 e) = Words.bytes (a.setIfInBounds i (UInt32.ofBitVec e)) := by
  subst hoff
  exact Words.bytes_set a i (UInt32.ofBitVec e) h


omit [XHost] in
/-- A 32-bit load at a literal offset `off = 4 * i` of an array's bytes: element `i`. -/
theorem word_at_off (a : Array UInt32) (i off : Nat) (hoff : off = 4 * i) (h : i < a.size) :
    wordOfBytes .W32 (List.take 4 (List.drop off (Words.bytes a))) = a[i]!.toBitVec := by
  subst hoff
  exact Words.word_at a i h

omit [XHost] in
/-- The load at offset 0 (X86WP drops the `List.drop 0`): element 0. -/
theorem word_at_zero (a : Array UInt32) (h : 0 < a.size) :
    wordOfBytes .W32 (List.take 4 (Words.bytes a)) = a[0]!.toBitVec := by
  have := Words.word_at a 0 h
  simpa using this

omit [XHost] in
/-- hiss's `add32` as the code adds: the second operand's bits plus the first's. -/
theorem add32_mk (a b : UInt32) : add32 a b = UInt32.ofBitVec (b.toBitVec + a.toBitVec) := by
  apply UInt32.eq_of_toBitVec_eq
  rw [add32_rot]

attribute [local xnorm] GooseAsm.Words.length_bytes Array.size_setIfInBounds

omit [XHost] in
/-- A region's first 8 bytes and the rest. -/
theorem split_front (c : BitVec 64) (m : Nat) (hm : 8 ≤ m) (hm' : m ≤ 2 ^ 64) :
    memRegion c m = memRegion c 8 ∗ memRegion (c + 8#64) (m - 8) := by
  have := memRegion_split c 8 (m - 8) (by omega)
  rwa [show 8 + (m - 8) = m by omega] at this

omit [XHost] in
/-- A 104-byte frame as thirteen 8-byte cells, from its bottom up. -/
theorem frame13 (b : BitVec 64) :
    memRegion b 104 = memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗
      memRegion (b + 24#64) 8 ∗ memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 ∗
      memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 8 ∗ memRegion (b + 80#64) 8 ∗
      memRegion (b + 88#64) 8 ∗ memRegion (b + 96#64) 8 := by
  rw [split_front b 104 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 96 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 88 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 80 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 72 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 64 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 56 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 48 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 40 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 32 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 24 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  rw [split_front _ 16 (by decide) (by decide)]
  simp only [Nat.reduceSub]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- A return: what the contract's outcome asks, from the memory: the state given back, out the words
hiss's function gives. -/
theorem block_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hs1 : x.state.size = 16) (hs2 : x.out.size = 16)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 104#64) 104 ∗
      (((t.regs.rdi.toBitVec ↦ₛ Words.bytes x.state) ∗
        (t.regs.rsi.toBitVec ↦ₛ Words.bytes (fin (Nat.repeat dr 10 x.state) x.state x.out 16))) ∗ R)) :
    blockC.Outcome 104 x R ra t ⟨st, ra⟩ := by
  have hok := chacha_block_ok _ _ hs1 hs2
  -- out's words kept opaque: unfolding `fin` over ten double rounds is what no check should try
  generalize fin (Nat.repeat dr 10 x.state) x.state x.out 16 = F at hm hok
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, hok⟩⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono ?_ (SepProp.entails_refl _)))) hm
  exact SepProp.sepConj_mono
    (Entails.sepExists_right (x.state, F) (Entails.pure_right hok (SepProp.entails_refl _)))
    (Entails.sepExists_right (x.state, F) (Entails.pure_right hok (SepProp.entails_refl _)))

/-- The region of the entry: the pushes, the slot stores, the sixteen loads and the trip count, into
the loop's head with no double round done. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (blockC.Outcome 104 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, ⟨hs1, hs2⟩, ⟨hw1, hw2⟩, hrs, hwr⟩ := hpre
  -- the arguments' bytes at this state's rdi and rsi, and the frame as thirteen cells below rsp
  rw [show blockC.pre x t.noMem = ((s.regs.rdi.toBitVec ↦ₛ Words.bytes x.state) ∗
      (s.regs.rsi.toBitVec ↦ₛ Words.bytes x.out)) by rw [hdi, hsi]; rfl, frame13]
  rw [show s.regs.rsp.toBitVec - 104#64 + 8#64 = s.regs.rsp.toBitVec - 96#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 16#64 = s.regs.rsp.toBitVec - 88#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 24#64 = s.regs.rsp.toBitVec - 80#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 32#64 = s.regs.rsp.toBitVec - 72#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 40#64 = s.regs.rsp.toBitVec - 64#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 48#64 = s.regs.rsp.toBitVec - 56#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 56#64 = s.regs.rsp.toBitVec - 48#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 64#64 = s.regs.rsp.toBitVec - 40#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 72#64 = s.regs.rsp.toBitVec - 32#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 80#64 = s.regs.rsp.toBitVec - 24#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 88#64 = s.regs.rsp.toBitVec - 16#64 by bv_omega, show s.regs.rsp.toBitVec - 104#64 + 96#64 = s.regs.rsp.toBitVec - 8#64 by bv_omega]
  have hlen1 : (Words.bytes x.state).length = 64 := by simp [hs1]
  have hlen2 : (Words.bytes x.out).length = 64 := by simp [hs2]
  xrun hk
  xcut (.loop 0)
  · refine ⟨by rw [hsp], hdf, hkept, trivial, hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hwr, by rw [← hdi]; exact hw1, by rw [← hsi]; exact hw2, by rw [← hsp]; exact hrs⟩
    all_goals simp only [Nat.repeat]
    · exact word_at_zero x.state (by omega)
    · exact word_at_off x.state 1 4 rfl (by omega)
    · exact word_at_off x.state 2 8 rfl (by omega)
    · exact word_at_off x.state 3 12 rfl (by omega)
    · exact word_at_off x.state 4 16 rfl (by omega)
    · exact word_at_off x.state 5 20 rfl (by omega)
    · exact word_at_off x.state 6 24 rfl (by omega)
    · exact word_at_off x.state 7 28 rfl (by omega)
    · exact word_at_off x.state 8 32 rfl (by omega)
    · exact word_at_off x.state 9 36 rfl (by omega)
    · exact word_at_off x.state 10 40 rfl (by omega)
    · exact word_at_off x.state 12 48 rfl (by omega)
    · exact word_at_off x.state 13 52 rfl (by omega)
    · exact word_at_off x.state 14 56 rfl (by omega)
    · exact word_at_off x.state 15 60 rfl (by omega)
  · simp only [Nat.repeat]
    obtain ⟨hb, hbp, h12, h13, h14, h15⟩ := hsaved
    rw [word_at_off x.state 11 44 rfl (by omega), hb, hbp, h12, h13, h14, h15, hdi, hsi] at hm
    xsep hm

set_option maxHeartbeats 4000000 in
/-- The region of the loop's head with `i` double rounds done: the double round, a quarter round at a
time; back to the head with `i + 1` done, or, the last trip, the sixteen stores to out and `.Lret`. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (blockC.Outcome 104 x R ra t) (.loop i) := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hdf, hkept, hi, hs1, hs2, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15,
    hwf, hw1, hw2, hrs⟩ := hpre
  have hlen1 : (Words.bytes x.state).length = 64 := by simp [hs1]
  have hlen2 : (Words.bytes x.out).length = 64 := by simp [hs2]
  have hWs : (Nat.repeat dr i x.state).size = 16 := by rw [size_repeat_dr, hs1]
  generalize hW : Nat.repeat dr i x.state = W at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h12 h13 h14 h15 hWs ⊢
  -- the column rounds
  xstep 13
  xgen q1
  have f1a : BitVec.setWidth 32 q1_rdx = (qr W[0]! W[4]! W[8]! W[12]!).1.toBitVec := by
    rw [← low32 hq1_rdx, h0, h4, h8, h12]; exact (qr_code _ _ _ _).1.symm
  have f1b : BitVec.setWidth 32 q1_r10 = (qr W[0]! W[4]! W[8]! W[12]!).2.1.toBitVec := by
    rw [← low32 hq1_r10, h0, h4, h8, h12]; exact (qr_code _ _ _ _).2.1.symm
  have f1c : BitVec.setWidth 32 q1_r14 = (qr W[0]! W[4]! W[8]! W[12]!).2.2.1.toBitVec := by
    rw [← low32 hq1_r14, h0, h4, h8, h12]; exact (qr_code _ _ _ _).2.2.1.symm
  have f1d : BitVec.setWidth 32 q1_rbx = (qr W[0]! W[4]! W[8]! W[12]!).2.2.2.toBitVec := by
    rw [← low32 hq1_rbx, h0, h4, h8, h12]; exact (qr_code _ _ _ _).2.2.2.symm
  clear hq1_rdx hq1_r10 hq1_r14 hq1_rbx
  xstep 12
  xgen q2
  have f2a : BitVec.setWidth 32 q2_rsi = (qr W[1]! W[5]! W[9]! W[13]!).1.toBitVec := by
    rw [← low32 hq2_rsi, h1, h5, h9, h13]; exact (qr_code _ _ _ _).1.symm
  have f2b : BitVec.setWidth 32 q2_r11 = (qr W[1]! W[5]! W[9]! W[13]!).2.1.toBitVec := by
    rw [← low32 hq2_r11, h1, h5, h9, h13]; exact (qr_code _ _ _ _).2.1.symm
  have f2c : BitVec.setWidth 32 q2_r15 = (qr W[1]! W[5]! W[9]! W[13]!).2.2.1.toBitVec := by
    rw [← low32 hq2_r15, h1, h5, h9, h13]; exact (qr_code _ _ _ _).2.2.1.symm
  have f2d : BitVec.setWidth 32 q2_r12 = (qr W[1]! W[5]! W[9]! W[13]!).2.2.2.toBitVec := by
    rw [← low32 hq2_r12, h1, h5, h9, h13]; exact (qr_code _ _ _ _).2.2.2.symm
  clear hq2_rsi hq2_r11 hq2_r15 hq2_r12
  xstep 13
  xgen q3
  -- the spill of x2 holds QR3's first word: its low half, generalized
  rw [low32 hq3_r8]
  have f3a : BitVec.setWidth 32 q3_r8 = (qr W[2]! W[6]! W[10]! W[14]!).1.toBitVec := by
    rw [← low32 hq3_r8, h2, h6, h10, h14]; exact (qr_code _ _ _ _).1.symm
  have f3b : BitVec.setWidth 32 q3_rcx = (qr W[2]! W[6]! W[10]! W[14]!).2.1.toBitVec := by
    rw [← low32 hq3_rcx, h2, h6, h10, h14]; exact (qr_code _ _ _ _).2.1.symm
  have f3c : BitVec.setWidth 32 q3_rbp = (qr W[2]! W[6]! W[10]! W[14]!).2.2.1.toBitVec := by
    rw [← low32 hq3_rbp, h2, h6, h10, h14]; exact (qr_code _ _ _ _).2.2.1.symm
  have f3d : BitVec.setWidth 32 q3_r13 = (qr W[2]! W[6]! W[10]! W[14]!).2.2.2.toBitVec := by
    rw [← low32 hq3_r13, h2, h6, h10, h14]; exact (qr_code _ _ _ _).2.2.2.symm
  clear hq3_r8 hq3_rcx hq3_rbp hq3_r13
  xstep 13
  xgen q4
  have f4a : BitVec.setWidth 32 q4_r9 = (qr W[3]! W[7]! W[11]! W[15]!).1.toBitVec := by
    rw [← low32 hq4_r9, h3, h7, h15]; exact (qr_code _ _ _ _).1.symm
  have f4b : BitVec.setWidth 32 q4_rax = (qr W[3]! W[7]! W[11]! W[15]!).2.1.toBitVec := by
    rw [← low32 hq4_rax, h3, h7, h15]; exact (qr_code _ _ _ _).2.1.symm
  have f4c : BitVec.setWidth 32 q4_r8 = (qr W[3]! W[7]! W[11]! W[15]!).2.2.1.toBitVec := by
    rw [← low32 hq4_r8, h3, h7, h15]; exact (qr_code _ _ _ _).2.2.1.symm
  have f4d : BitVec.setWidth 32 q4_rdi = (qr W[3]! W[7]! W[11]! W[15]!).2.2.2.toBitVec := by
    rw [← low32 hq4_rdi, h3, h7, h15]; exact (qr_code _ _ _ _).2.2.2.symm
  clear hq4_r9 hq4_rax hq4_r8 hq4_rdi
  -- the diagonal rounds, of the column rounds' words
  xstep 12
  xgen q5
  have f5a : BitVec.setWidth 32 q5_rdx = (qr (qr W[0]! W[4]! W[8]! W[12]!).1 (qr W[1]! W[5]! W[9]! W[13]!).2.1
      (qr W[2]! W[6]! W[10]! W[14]!).2.2.1 (qr W[3]! W[7]! W[11]! W[15]!).2.2.2).1.toBitVec := by
    rw [← low32 hq5_rdx, f1a, f2b, f3c, f4d]; exact (qr_code _ _ _ _).1.symm
  have f5b : BitVec.setWidth 32 q5_r11 = (qr (qr W[0]! W[4]! W[8]! W[12]!).1 (qr W[1]! W[5]! W[9]! W[13]!).2.1
      (qr W[2]! W[6]! W[10]! W[14]!).2.2.1 (qr W[3]! W[7]! W[11]! W[15]!).2.2.2).2.1.toBitVec := by
    rw [← low32 hq5_r11, f1a, f2b, f3c, f4d]; exact (qr_code _ _ _ _).2.1.symm
  have f5c : BitVec.setWidth 32 q5_rbp = (qr (qr W[0]! W[4]! W[8]! W[12]!).1 (qr W[1]! W[5]! W[9]! W[13]!).2.1
      (qr W[2]! W[6]! W[10]! W[14]!).2.2.1 (qr W[3]! W[7]! W[11]! W[15]!).2.2.2).2.2.1.toBitVec := by
    rw [← low32 hq5_rbp, f1a, f2b, f3c, f4d]; exact (qr_code _ _ _ _).2.2.1.symm
  have f5d : BitVec.setWidth 32 q5_rdi = (qr (qr W[0]! W[4]! W[8]! W[12]!).1 (qr W[1]! W[5]! W[9]! W[13]!).2.1
      (qr W[2]! W[6]! W[10]! W[14]!).2.2.1 (qr W[3]! W[7]! W[11]! W[15]!).2.2.2).2.2.2.toBitVec := by
    rw [← low32 hq5_rdi, f1a, f2b, f3c, f4d]; exact (qr_code _ _ _ _).2.2.2.symm
  clear hq5_rdx hq5_r11 hq5_rbp hq5_rdi
  xstep 12
  xgen q6
  have f6a : BitVec.setWidth 32 q6_rsi = (qr (qr W[1]! W[5]! W[9]! W[13]!).1 (qr W[2]! W[6]! W[10]! W[14]!).2.1
      (qr W[3]! W[7]! W[11]! W[15]!).2.2.1 (qr W[0]! W[4]! W[8]! W[12]!).2.2.2).1.toBitVec := by
    rw [← low32 hq6_rsi, f2a, f3b, f4c, f1d]; exact (qr_code _ _ _ _).1.symm
  have f6b : BitVec.setWidth 32 q6_rcx = (qr (qr W[1]! W[5]! W[9]! W[13]!).1 (qr W[2]! W[6]! W[10]! W[14]!).2.1
      (qr W[3]! W[7]! W[11]! W[15]!).2.2.1 (qr W[0]! W[4]! W[8]! W[12]!).2.2.2).2.1.toBitVec := by
    rw [← low32 hq6_rcx, f2a, f3b, f4c, f1d]; exact (qr_code _ _ _ _).2.1.symm
  have f6c : BitVec.setWidth 32 q6_r8 = (qr (qr W[1]! W[5]! W[9]! W[13]!).1 (qr W[2]! W[6]! W[10]! W[14]!).2.1
      (qr W[3]! W[7]! W[11]! W[15]!).2.2.1 (qr W[0]! W[4]! W[8]! W[12]!).2.2.2).2.2.1.toBitVec := by
    rw [← low32 hq6_r8, f2a, f3b, f4c, f1d]; exact (qr_code _ _ _ _).2.2.1.symm
  have f6d : BitVec.setWidth 32 q6_rbx = (qr (qr W[1]! W[5]! W[9]! W[13]!).1 (qr W[2]! W[6]! W[10]! W[14]!).2.1
      (qr W[3]! W[7]! W[11]! W[15]!).2.2.1 (qr W[0]! W[4]! W[8]! W[12]!).2.2.2).2.2.2.toBitVec := by
    rw [← low32 hq6_rbx, f2a, f3b, f4c, f1d]; exact (qr_code _ _ _ _).2.2.2.symm
  clear hq6_rsi hq6_rcx hq6_r8 hq6_rbx
  xstep 14
  xgen q7
  have f7a : BitVec.setWidth 32 q7_r8 = (qr (qr W[2]! W[6]! W[10]! W[14]!).1 (qr W[3]! W[7]! W[11]! W[15]!).2.1
      (qr W[0]! W[4]! W[8]! W[12]!).2.2.1 (qr W[1]! W[5]! W[9]! W[13]!).2.2.2).1.toBitVec := by
    rw [← low32 hq7_r8, f3a, f4b, f1c, f2d]; exact (qr_code _ _ _ _).1.symm
  have f7b : BitVec.setWidth 32 q7_rax = (qr (qr W[2]! W[6]! W[10]! W[14]!).1 (qr W[3]! W[7]! W[11]! W[15]!).2.1
      (qr W[0]! W[4]! W[8]! W[12]!).2.2.1 (qr W[1]! W[5]! W[9]! W[13]!).2.2.2).2.1.toBitVec := by
    rw [← low32 hq7_rax, f3a, f4b, f1c, f2d]; exact (qr_code _ _ _ _).2.1.symm
  have f7c : BitVec.setWidth 32 q7_r14 = (qr (qr W[2]! W[6]! W[10]! W[14]!).1 (qr W[3]! W[7]! W[11]! W[15]!).2.1
      (qr W[0]! W[4]! W[8]! W[12]!).2.2.1 (qr W[1]! W[5]! W[9]! W[13]!).2.2.2).2.2.1.toBitVec := by
    rw [← low32 hq7_r14, f3a, f4b, f1c, f2d]; exact (qr_code _ _ _ _).2.2.1.symm
  have f7d : BitVec.setWidth 32 q7_r12 = (qr (qr W[2]! W[6]! W[10]! W[14]!).1 (qr W[3]! W[7]! W[11]! W[15]!).2.1
      (qr W[0]! W[4]! W[8]! W[12]!).2.2.1 (qr W[1]! W[5]! W[9]! W[13]!).2.2.2).2.2.2.toBitVec := by
    rw [← low32 hq7_r12, f3a, f4b, f1c, f2d]; exact (qr_code _ _ _ _).2.2.2.symm
  clear hq7_r8 hq7_rax hq7_r14 hq7_r12
  xstep 12
  xgen q8
  have f8a : BitVec.setWidth 32 q8_r9 = (qr (qr W[3]! W[7]! W[11]! W[15]!).1 (qr W[0]! W[4]! W[8]! W[12]!).2.1
      (qr W[1]! W[5]! W[9]! W[13]!).2.2.1 (qr W[2]! W[6]! W[10]! W[14]!).2.2.2).1.toBitVec := by
    rw [← low32 hq8_r9, f4a, f1b, f2c, f3d]; exact (qr_code _ _ _ _).1.symm
  have f8b : BitVec.setWidth 32 q8_r10 = (qr (qr W[3]! W[7]! W[11]! W[15]!).1 (qr W[0]! W[4]! W[8]! W[12]!).2.1
      (qr W[1]! W[5]! W[9]! W[13]!).2.2.1 (qr W[2]! W[6]! W[10]! W[14]!).2.2.2).2.1.toBitVec := by
    rw [← low32 hq8_r10, f4a, f1b, f2c, f3d]; exact (qr_code _ _ _ _).2.1.symm
  have f8c : BitVec.setWidth 32 q8_r15 = (qr (qr W[3]! W[7]! W[11]! W[15]!).1 (qr W[0]! W[4]! W[8]! W[12]!).2.1
      (qr W[1]! W[5]! W[9]! W[13]!).2.2.1 (qr W[2]! W[6]! W[10]! W[14]!).2.2.2).2.2.1.toBitVec := by
    rw [← low32 hq8_r15, f4a, f1b, f2c, f3d]; exact (qr_code _ _ _ _).2.2.1.symm
  have f8d : BitVec.setWidth 32 q8_r13 = (qr (qr W[3]! W[7]! W[11]! W[15]!).1 (qr W[0]! W[4]! W[8]! W[12]!).2.1
      (qr W[1]! W[5]! W[9]! W[13]!).2.2.1 (qr W[2]! W[6]! W[10]! W[14]!).2.2.2).2.2.2.toBitVec := by
    rw [← low32 hq8_r13, f4a, f1b, f2c, f3d]; exact (qr_code _ _ _ _).2.2.2.symm
  clear hq8_r9 hq8_r10 hq8_r15 hq8_r13
  -- the counter and the back edge
  xstep 2
  · rename_i hne
    have hi1 : i + 1 < 10 := by
      have h : BitVec.ofNat 64 (10 - i) - 1#64 ≠ 0#64 := by simpa using hne
      refine Nat.lt_of_not_le fun hc => h ?_
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := dr_words W hWs
    have hN : Nat.repeat dr (i + 1) x.state = dr W := by rw [← hW]; simp only [Nat.repeat]
    rw [counter_step hi1, f6c, ← e11, ← hN]
    xcut (.loop (i + 1))
    · refine ⟨hsp, hdf, hkept, hi1, hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hwf, hw1, hw2, hrs⟩
      · show BitVec.setWidth 32 q5_rdx = _; rw [hN, e0]; exact f5a
      · show BitVec.setWidth 32 q6_rsi = _; rw [hN, e1]; exact f6a
      · show BitVec.setWidth 32 q7_r8 = _; rw [hN, e2]; exact f7a
      · show BitVec.setWidth 32 q8_r9 = _; rw [hN, e3]; exact f8a
      · show BitVec.setWidth 32 q8_r10 = _; rw [hN, e4]; exact f8b
      · show BitVec.setWidth 32 q5_r11 = _; rw [hN, e5]; exact f5b
      · show BitVec.setWidth 32 q6_rcx = _; rw [hN, e6]; exact f6b
      · show BitVec.setWidth 32 q7_rax = _; rw [hN, e7]; exact f7b
      · show BitVec.setWidth 32 q7_r14 = _; rw [hN, e8]; exact f7c
      · show BitVec.setWidth 32 q8_r15 = _; rw [hN, e9]; exact f8c
      · show BitVec.setWidth 32 q5_rbp = _; rw [hN, e10]; exact f5c
      · show BitVec.setWidth 32 q6_rbx = _; rw [hN, e12]; exact f6d
      · show BitVec.setWidth 32 q7_r12 = _; rw [hN, e13]; exact f7d
      · show BitVec.setWidth 32 q8_r13 = _; rw [hN, e14]; exact f8d
      · show BitVec.setWidth 32 q5_rdi = _; rw [hN, e15]; exact f5d
    · rw [show 9 - i = 10 - (i + 1) by omega, split8 _ 40 (by decide)]
      xsep hm
    · omega
  · -- the last trip: the epilogue, each word of out the state's added in, stored
    rename_i hz
    have hi9 : i = 9 := by
      have h := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h
      omega
    xstep 5
    rw [bytes_set_off x.out 0 0 rfl (by omega)]
    xstep 3
    rw [bytes_set_off _ 1 4 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 2 8 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 3 12 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 4 16 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 5 20 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 6 24 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 7 28 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 8 32 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 9 36 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 10 40 rfl (by simp; omega)]
    xstep 3
    rw [bytes_set_off _ 11 44 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 12 48 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 13 52 rfl (by simp; omega)]
    xstep 2
    rw [bytes_set_off _ 14 56 rfl (by simp; omega)]
    xstep 3
    rw [bytes_set_off _ 15 60 rfl (by simp; omega)]
    xrun hk
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := dr_words W hWs
    have hN : Nat.repeat dr 10 x.state = dr W := by subst hi9; rw [← hW]; simp only [Nat.repeat]
    -- out's words: the state's word plus the double rounds' word, `add32` as `fin` writes it
    rw [word_at_zero x.state (by omega), word_at_off x.state 1 4 rfl (by omega),
      word_at_off x.state 2 8 rfl (by omega), word_at_off x.state 3 12 rfl (by omega),
      word_at_off x.state 4 16 rfl (by omega), word_at_off x.state 5 20 rfl (by omega),
      word_at_off x.state 6 24 rfl (by omega), word_at_off x.state 7 28 rfl (by omega),
      word_at_off x.state 8 32 rfl (by omega), word_at_off x.state 9 36 rfl (by omega),
      word_at_off x.state 10 40 rfl (by omega), word_at_off x.state 11 44 rfl (by omega),
      word_at_off x.state 12 48 rfl (by omega), word_at_off x.state 13 52 rfl (by omega),
      word_at_off x.state 14 56 rfl (by omega), word_at_off x.state 15 60 rfl (by omega),
      f5a, f6a, f7a, f8a, f8b, f5b, f6b, f7b, f7c, f8c, f5c, f6c, f6d, f7d, f8d, f5d]
    simp only [← add32_mk]
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14,
      ← e15, ← hN]
    xcut .done
    · exact ⟨hsp, hdf, hkept, hs1, hs2, hwf, hrs⟩
    · simp only [fin]
      rw [split8 _ 8 (by decide), split8 _ 40 (by decide), split8 _ 48 (by decide)]
      xsep hm
    · omega

/-- The region of `.Lret`: `add rsp, 56`, the six `pop`s that give the caller's registers back, and
`ret`. -/
theorem r_done {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (blockC.Outcome 104 x R ra t) .done := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hdf, hkept, hs1, hs2, hwf, hrs⟩ := hpre
  have hrs' : RdOK (s.regs.rsp.toBitVec + 104#64) 8 := by
    rw [hsp, show t.regs.rsp.toBitVec - 104#64 + 104#64 = t.regs.rsp.toBitVec by bv_omega]; exact hrs
  xrun hk
  xend
  refine block_ret (by show s.regs.rsp.toBitVec + 112#64 = _; rw [hsp]; bv_omega) hdf
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hkept hs1 hs2 ?_
  have hret : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 := by rw [hsp]; bv_omega
  rw [frame13, ← hsp, hret]
  xsep hm

/-- **The emitted `chacha_block` meets its contract** on every host that holds its code, at every
placement `k`: it returns with out holding hiss's words and the state given back. -/
theorem chacha_block_meets_code {k : Nat} (hk : XInfixAt code k) :
    blockC.Meets 104 (Kraken.Labels.label! "gg_chacha_block_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i | .done => r_done hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs, hacc,
      hstk.ret (by decide), hstk.2.within (by simp)⟩
    hmem

end GooseAsm.ChachaBlock
