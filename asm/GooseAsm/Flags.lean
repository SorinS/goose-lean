/-!
# From X86WP's flags to hiss's comparisons

goose-goose compiles a comparison to `cmp` (or `test`) and a `setcc`, `cmovcc` or
`jcc` that reads the flags. X86WP's normaliser (`X86WP.Cond`, in `xrun`'s rule
table) already turns the condition after `cmp b, a` into a comparison of bit
vectors of the operand's width: `b.ult a` for `b`, `!(b.ult a)` for `ae`,
`a.ult b` for `a`, `b.slt a` for `l`, `b.sle a` for `le`, `a.slt b` for `g`,
`!(b.slt a)` for `ge`, `b == a` for `e`, `!(b == a)` for `ne`; after `test v, v`,
`l` and `s` are `v.msb` and `e` is `v == 0`. Two steps remain between that and a
specification, and this module holds the lemmas for both, for every proof that
needs them:

1. **The width.** goose-goose compares an 8- or 16-bit argument in its 32-bit
   register, which the narrow-args convention has the caller extend to 32 bits
   as its type is: zero-extended if unsigned, sign-extended if signed. The
   comparison of the extended values is then the comparison of the values
   (`ult_setWidth`, `slt_signExtend` and the others), and an immediate that
   fits the narrow type compares as the narrow constant (`ult_setWidth_ofNat`
   and the others). This is where a contract's assumption about the bits above
   an argument's type gets used.
2. **hiss's types.** hiss writes `a < b` on `UInt16`, `Int16` and the other
   fixed-width types, Lean's own, whose comparisons are those of `toBitVec`:
   unsigned for `UIntN`, signed for `IntN`. The lemmas at the end give them in
   the forms X86WP leaves, as propositions (an `if`'s condition) and as
   booleans (a `bool` result).
-/

namespace GooseAsm.Flags

variable {n m : Nat}

/-! ## Zero-extended values: unsigned 8- and 16-bit arguments -/

theorem ult_setWidth (h : n ≤ m) (a b : BitVec n) :
    (a.setWidth m).ult (b.setWidth m) = a.ult b := by
  simp only [BitVec.ult_eq_decide, BitVec.toNat_setWidth_of_le h]

theorem ule_setWidth (h : n ≤ m) (a b : BitVec n) :
    (a.setWidth m).ule (b.setWidth m) = a.ule b := by
  simp only [BitVec.ule, BitVec.toNat_setWidth_of_le h]

theorem beq_setWidth (h : n ≤ m) (a b : BitVec n) :
    (a.setWidth m == b.setWidth m) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_setWidth_of_le h]

/-- `cmp r, k` for an immediate `k` of the narrow type: `k` is the extension of the
narrow constant. -/
theorem ult_setWidth_ofNat (h : n ≤ m) (a : BitVec n) {k : Nat} (hk : k < 2 ^ n) :
    (a.setWidth m).ult (BitVec.ofNat m k) = a.ult (BitVec.ofNat n k) := by
  have hk' : k < 2 ^ m := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) h)
  simp only [BitVec.ult_eq_decide, BitVec.toNat_setWidth_of_le h, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk']

/-- The other order, which `a` (above) and `be` read after `cmp r, k`. -/
theorem ofNat_ult_setWidth (h : n ≤ m) (a : BitVec n) {k : Nat} (hk : k < 2 ^ n) :
    (BitVec.ofNat m k).ult (a.setWidth m) = (BitVec.ofNat n k).ult a := by
  have hk' : k < 2 ^ m := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) h)
  simp only [BitVec.ult_eq_decide, BitVec.toNat_setWidth_of_le h, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk']

theorem beq_setWidth_ofNat (h : n ≤ m) (a : BitVec n) {k : Nat} (hk : k < 2 ^ n) :
    (a.setWidth m == BitVec.ofNat m k) = (a == BitVec.ofNat n k) := by
  have hk' : k < 2 ^ m := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) h)
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_setWidth_of_le h, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk']

/-! ## Sign-extended values: signed 8- and 16-bit arguments -/

theorem slt_signExtend (h : n ≤ m) (a b : BitVec n) :
    (a.signExtend m).slt (b.signExtend m) = a.slt b := by
  simp only [BitVec.slt_eq_decide, BitVec.toInt_signExtend_of_le h]

theorem sle_signExtend (h : n ≤ m) (a b : BitVec n) :
    (a.signExtend m).sle (b.signExtend m) = a.sle b := by
  simp only [BitVec.sle, BitVec.toInt_signExtend_of_le h]

theorem beq_signExtend (h : n ≤ m) (a b : BitVec n) :
    (a.signExtend m == b.signExtend m) = (a == b) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le h]

/-- `test r, r` and `l` or `s` on a sign-extended value: its sign. -/
theorem msb_signExtend (h : n ≤ m) (a : BitVec n) : (a.signExtend m).msb = a.msb := by
  rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.toInt_signExtend_of_le h]

/-! ## Narrow results -/

/-- The low `n` bits of a sign-extended value are the value: an 8- or 16-bit result
computed from sign-extended arguments. -/
theorem setWidth_signExtend (h : n ≤ m) (a : BitVec n) : (a.signExtend m).setWidth n = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    Nat.lt_of_lt_of_le hi h, ↓reduceIte]

/-! ## hiss's comparisons

hiss translates Goose's `u8` to `i64` as Lean's `UInt8` to `Int64`, whose
comparisons are those of their bits: unsigned for `UIntN`, signed for `IntN`.
Here they are in the forms X86WP leaves, for each of the eight types: as
propositions, for an `if`'s condition (`lt_iff_ult`, `lt_iff_slt`, ...), and as
booleans, for a `bool` result (`decide_lt`, ..., and `beq_iff` for `==`).
`a > b` is `b < a` (`gt_iff_lt`), and `BitVec.sle_eq_not_slt` and
`BitVec.ule_eq_not_ult` turn a test around, as the code often does
(`if x > hi` becomes `cmp x, hi` and a move if `le`). -/

set_option hygiene false in
/-- The comparisons of an unsigned type: those of its bits, unsigned. -/
local macro "unsigned_comparisons" T:ident : command => `(
  namespace $T
  theorem lt_iff_ult {a b : $T} : a < b ↔ a.toBitVec.ult b.toBitVec = true := by
    rw [BitVec.ult_iff_lt]; exact Iff.rfl
  theorem le_iff_ule {a b : $T} : a ≤ b ↔ a.toBitVec.ule b.toBitVec = true := by
    rw [BitVec.ule_iff_le]; exact Iff.rfl
  theorem decide_lt (a b : $T) : decide (a < b) = a.toBitVec.ult b.toBitVec := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact lt_iff_ult
  theorem decide_le (a b : $T) : decide (a ≤ b) = a.toBitVec.ule b.toBitVec := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact le_iff_ule
  theorem beq_iff (a b : $T) : (a == b) = (a.toBitVec == b.toBitVec) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact $(Lean.mkIdent (T.getId ++ `toBitVec_inj)).symm
  end $T)

set_option hygiene false in
/-- The comparisons of a signed type: those of its bits, signed. -/
local macro "signed_comparisons" T:ident : command => `(
  namespace $T
  theorem lt_iff_slt {a b : $T} : a < b ↔ a.toBitVec.slt b.toBitVec = true := Iff.rfl
  theorem le_iff_sle {a b : $T} : a ≤ b ↔ a.toBitVec.sle b.toBitVec = true := Iff.rfl
  theorem decide_lt (a b : $T) : decide (a < b) = a.toBitVec.slt b.toBitVec := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact lt_iff_slt
  theorem decide_le (a b : $T) : decide (a ≤ b) = a.toBitVec.sle b.toBitVec := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact le_iff_sle
  theorem beq_iff (a b : $T) : (a == b) = (a.toBitVec == b.toBitVec) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact $(Lean.mkIdent (T.getId ++ `toBitVec_inj)).symm
  end $T)

unsigned_comparisons UInt8
unsigned_comparisons UInt16
unsigned_comparisons UInt32
unsigned_comparisons UInt64
signed_comparisons Int8
signed_comparisons Int16
signed_comparisons Int32
signed_comparisons Int64

/-- A `bool` result, as goose-goose's code leaves it in the low 8 bits of `rax`
(`setcc` writes `BitVec.ofNat 8` of the condition): the `uint8_t` 0 or 1 that C
passes. -/
theorem toBitVec_toUInt8 (b : Bool) : b.toUInt8.toBitVec = BitVec.ofNat 8 b.toNat := by
  cases b <;> rfl

end GooseAsm.Flags
