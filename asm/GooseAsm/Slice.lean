import Hiss

/-!
# A slice in memory

hiss translates a Goose slice `const u8[:]` to its elements, an `Array UInt8`. goose-goose passes it as
goose's C does, a `gg_slice { void *data; int64_t len; }` by value: System V gives the two words two
argument registers, the pointer then the length. A contract describes the elements where the pointer
points: `Slice.bytes` is the array as the bytes a points-to assertion holds.
-/

namespace GooseAsm.Slice

/-- The elements of a `u8` slice as bytes, for a points-to assertion (`p ↦ᵣ bytes a`). -/
def bytes (a : Array UInt8) : List (BitVec 8) := a.toList.map UInt8.toBitVec

@[simp] theorem length_bytes (a : Array UInt8) : (bytes a).length = a.size := by
  simp [bytes]

end GooseAsm.Slice
