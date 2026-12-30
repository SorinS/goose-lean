import X86WP.Heap.Window

/-!
# An array of `u32` in memory

hiss translates a Goose array `u32[N]` to its elements, an `Array UInt32`. goose-goose passes a
reference to one, `u32[N]&`, as goose's C passes it, a pointer to the `4 * N` bytes of its
elements: one argument register (the header's `&64` for `u32[16]&`). A contract describes the
elements where the pointer points: `Words.bytes` is the array as the bytes a points-to assertion
holds, each element's four bytes in little-endian order, as x86 stores a 32-bit word.
-/

open X86WP.Heap

namespace GooseAsm.Words

/-- The four bytes of a `u32`, little-endian: bits 0..7 first. -/
def word (w : UInt32) : List (BitVec 8) :=
  [w.toBitVec.extractLsb' 0 8, w.toBitVec.extractLsb' 8 8, w.toBitVec.extractLsb' 16 8,
    w.toBitVec.extractLsb' 24 8]

/-- The elements of a `u32` array as bytes, for a points-to assertion (`p ↦ₛ bytes a`). -/
def bytes (a : Array UInt32) : List (BitVec 8) := a.toList.flatMap word

@[simp] theorem length_word (w : UInt32) : (word w).length = 4 := rfl

/-- A word's bytes are the ones Kraken's memory holds for a 32-bit store. -/
theorem word_eq_bytesW (w : UInt32) : word w = bytesW .W32 w.toBitVec := by
  rw [bytesW_W32]; rfl

/-- The bytes of a list of words. -/
theorem flatMap_length (l : List UInt32) : (l.flatMap word).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons w ws ih => simp only [List.flatMap_cons, List.length_append, length_word, ih, List.length_cons]; omega

@[simp] theorem length_bytes (a : Array UInt32) : (bytes a).length = 4 * a.size := by
  rw [bytes, flatMap_length, Array.length_toList]

/-- The bytes from word `i` on. -/
theorem drop_flatMap (l : List UInt32) (i : Nat) :
    (l.flatMap word).drop (4 * i) = (l.drop i).flatMap word := by
  induction l generalizing i with
  | nil => simp
  | cons w ws ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.flatMap_cons, show 4 * (i + 1) = (word w).length + 4 * i by simp; omega,
        ← List.drop_drop, List.drop_left, ih, List.drop_succ_cons]

/-- The bytes before word `i`. -/
theorem take_flatMap (l : List UInt32) (i : Nat) :
    (l.flatMap word).take (4 * i) = (l.take i).flatMap word := by
  induction l generalizing i with
  | nil => simp
  | cons w ws ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.flatMap_cons, show 4 * (i + 1) = (word w).length + 4 * i by simp; omega,
        List.take_append, List.take_of_length_le (by simp), Nat.add_sub_cancel_left, ih,
        List.take_succ_cons, List.flatMap_cons]

/-- The four bytes a 32-bit load reads at offset `4 * i` of an array's bytes: element `i`. -/
theorem word_at (a : Array UInt32) (i : Nat) (h : i < a.size) :
    wordOfBytes .W32 (List.take 4 (List.drop (4 * i) (bytes a))) = a[i]!.toBitVec := by
  have hl : i < a.toList.length := by simpa using h
  rw [bytes, drop_flatMap, List.drop_eq_getElem_cons hl, List.flatMap_cons,
    List.take_left' (by simp), word_eq_bytesW, wordOfBytes_bytesW, getElem!_pos a i h]
  simp

/-- A 32-bit store at offset `4 * i` of an array's bytes (X86WP's `replaceWindow`): the array with
element `i` set. -/
theorem bytes_set (a : Array UInt32) (i : Nat) (v : UInt32) (h : i < a.size) :
    replaceWindow (bytes a) (4 * i) 4 (bytesW .W32 v.toBitVec) = bytes (a.setIfInBounds i v) := by
  have hl : i < a.toList.length := by simpa using h
  unfold replaceWindow bytes
  rw [Array.toList_setIfInBounds, List.set_eq_take_append_cons_drop, ite_eq_left (by simpa using hl),
    take_flatMap, show 4 * i + 4 = 4 * (i + 1) by omega, drop_flatMap, ← word_eq_bytesW]
  simp [List.flatMap_append]

end GooseAsm.Words
