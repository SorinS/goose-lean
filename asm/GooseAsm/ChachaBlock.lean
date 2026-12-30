import GooseAsm.QuarterRound

/-!
# hiss's `chacha_block`: ten double rounds, then the state added in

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
indices, the others unchanged), and `qr_code` a quarter round's four words as the code computes them,
in X86WP's operand order (as `QuarterRound`'s steps), which is how goose-goose's double round, the
loop's body, computes each of its eight. No theorem here concludes `Contract.Meets`: the code's proof
is not done (the README says how far it got).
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

end GooseAsm.ChachaBlock
