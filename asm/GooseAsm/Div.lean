import Hiss

/-!
# hiss's division, as `div` computes it

hiss translates Goose's `/` and `%` to `Hiss.div` and `Hiss.emod`, results in `Hiss.Res`: an
`Except` whose error is the abort, `.divByZero` for a zero divisor. A function that divides is a
`Res` of its result, its steps joined by `←`, so a zero divisor's error is the function's.

`div` of 32 bits after `xor edx, edx` leaves `BitVec`'s unsigned quotient in `eax` and remainder in
`edx` (X86WP's `wpS_divl_hi0`), when the divisor is not zero. These lemmas are hiss's side of that:
for `u32`s with a divisor whose bits are not zero, `Hiss.div` and `Hiss.emod` succeed with those
bit vectors (Goose's unsigned `%` is the Euclidean remainder, which for unsigned values is the
remainder), and with a zero divisor both are the error `.divByZero`, the abort that goose-goose's
code reaches as a call of the runtime's `gg_asm_division_by_zero`.
-/

open Hiss

namespace GooseAsm.Div

/-- A `u32` whose bits are not zero is not zero as hiss's integer. -/
theorem UInt32.toInt_ne_zero (b : UInt32) (hb : b.toBitVec ≠ 0) : GooseInt.toInt b ≠ 0 := by
  rw [goose_int_toInt_u32]
  intro h
  apply hb
  apply BitVec.eq_of_toNat_eq
  have : b.toNat = 0 := by exact_mod_cast h
  rw [← UInt32.toNat_toBitVec] at this
  simpa using this

/-- hiss's `/` of `u32`s, the divisor not zero: the unsigned quotient of the bits. -/
theorem UInt32.div_ok (a b : UInt32) (hb : b.toBitVec ≠ 0) :
    Hiss.div a b = .ok (UInt32.ofBitVec (a.toBitVec / b.toBitVec)) := by
  rw [Hiss.div_of_ne_zero_uint a b rfl (UInt32.toInt_ne_zero b hb)]
  congr 1
  apply UInt32.toBitVec_inj.mp
  show BitVec.ofInt 32 (Int.tdiv (a.toNat : Int) (b.toNat : Int)) = a.toBitVec / b.toBitVec
  rw [show Int.tdiv (a.toNat : Int) (b.toNat : Int) = ((a.toNat / b.toNat : Nat) : Int) from rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_udiv, ← UInt32.toNat_toBitVec, ← UInt32.toNat_toBitVec]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toBitVec.isLt)

/-- hiss's `%` of `u32`s, the divisor not zero: the unsigned remainder of the bits. -/
theorem UInt32.emod_ok (a b : UInt32) (hb : b.toBitVec ≠ 0) :
    Hiss.emod a b = .ok (UInt32.ofBitVec (a.toBitVec % b.toBitVec)) := by
  rw [Hiss.emod_of_ne_zero_uint a b (UInt32.toInt_ne_zero b hb)]
  congr 1
  apply UInt32.toBitVec_inj.mp
  show BitVec.ofInt 32 (Int.emod (a.toNat : Int) (b.toNat : Int)) = a.toBitVec % b.toBitVec
  rw [show Int.emod (a.toNat : Int) (b.toNat : Int) = ((a.toNat % b.toNat : Nat) : Int) from rfl,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_umod, ← UInt32.toNat_toBitVec, ← UInt32.toNat_toBitVec]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.toBitVec.isLt)

/-- hiss's `/` of `u32`s by zero: the abort `.divByZero`. -/
theorem UInt32.div_zero (a b : UInt32) (hb : b.toBitVec = 0) : Hiss.div a b = .error .divByZero := by
  apply Hiss.div_zero
  rw [goose_int_toInt_u32, ← UInt32.toNat_toBitVec, hb]; rfl

/-- hiss's `%` of `u32`s by zero: the abort `.divByZero`. -/
theorem UInt32.emod_zero (a b : UInt32) (hb : b.toBitVec = 0) :
    Hiss.emod a b = .error .divByZero := by
  apply Hiss.emod_zero
  rw [goose_int_toInt_u32, ← UInt32.toNat_toBitVec, hb]; rfl

end GooseAsm.Div
