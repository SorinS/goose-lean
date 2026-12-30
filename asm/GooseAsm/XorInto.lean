import X86WP.Loop.Tactic
import X86WP.Rules.Window
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.XorInto
import GooseAsm.Blocks
import GooseAsm.Slice

open Kraken.X64
open Kraken.X64.Parser

/-!
# `xor_into`: a loop that writes memory

`text/xor_into/xor_into.goose` xors one byte slice into another, `for i in 0..dst.len { dst[i] =
dst[i] ^ src[i]; }`, as ChaCha20 xors its keystream into the message: a store per byte through `dst`,
a read of `src`, and `src[i]`'s bounds check, which panics where `src` is shorter than `dst`. Two tools
read that same file:

- goose-goose's assembly backend (B2.5, with `--all`: its loop rule keeps a loop over memory in C)
  compiled it to `text/xor_into/xor_into.asm`. The slices arrive as goose's C passes two `gg_slice {
  void *data; int64_t len; }`, `dst` in `rdi` and `rsi`, `src` in `rdx` and `rcx`; the loop counts an
  index up in `r8`, rotated, its test at the bottom and a copy before it, both signed as the C's
  `int64_t` is. `src[i]`'s bounds check is the C's `gg_index`, an unsigned compare of the index with
  the length; `dst[i]`'s two (the store's and the load's) are not there, the index being below
  `dst`'s length by the loop's own bound, so the first check that can fail, in the C's order too, is
  `src[i]`'s:

  ```
  gg_xor_into_1:  xor r8d, r8d                 ; i = 0
                  test rsi, rsi                ; no trip for an empty dst
                  jle .L3
  .L1:            cmp r8, rcx                  ; src[i]'s bounds check
                  jae .Lbounds
                  movzx r9d, byte [rdx+r8]     ; src[i]
                  xor [rdi+r8], r9b            ; dst[i] ^= src[i]: a load and a store
                  add r8, 1
                  cmp r8, rsi
                  jl .L1
  .L3:            nop
                  ret
                  ...                          ; fifteen nops, which no path runs
  .Lbounds:       sub rsp, 8
                  call gg_asm_index_out_of_bounds
  ```

- hiss translated it to `GooseAsm/Spec/XorInto.lean`. Each slice is its elements, an `Array UInt8`;
  `dst`, which the function may write (`u8[:]`, not `const u8[:]`), is a `let mut` that the function
  returns: `xor_into dst src : Hiss.Res (Array UInt8)`, `dst` after the loop. The loop is a `for` over
  the legacy range `[0 : Hiss.rangeCount 0 (Hiss.len dst)]` in `Res`, its body `Hiss.set` of `dst` at
  `i` with `Hiss.get dst i ^^^ Hiss.get src i`; where `src` is shorter, the `get` of `src` at `i =
  src.size` is `.error .outOfBounds`. A body that may fail does not make a plain fold: Lean's
  `List.forIn_yield_eq_foldlM` makes it a fold in `Res`, of `trip` (`xor_into_eq`). `done dst src i`
  is `dst` after `i` trips; hiss's value is `done dst src dst.size` where `src` is as long as `dst`
  at least (`xor_into_ok`), and `.error .outOfBounds` where it is shorter (`xor_into_short`).

**The contract** writes memory. The ghost is hiss's parameters, the two slices' elements; each slice
is two registers, the pointer then the length. `args` says each length register, read as goose's
`int64_t` length, is the number of elements (so below `2 ^ 63`). `pre` is `dst`'s elements as
read-write bytes at `rdi` and `src`'s as read-only bytes at `rdx`, `acc` makes the first writable and
the second readable, and `post` gives `src`'s bytes back as they were and `dst`'s as the elements
hiss's function succeeds with: `∃∗ v, ⌜xor_into dst src = .ok v⌝ ∗ rdi ↦ₛ Slice.bytes v`. `res` says
the return happens where hiss's function succeeds; nothing is said of `rax` (the function is
`void`). `ends` is the panic outcome, as `grid_cell`'s is: hiss's function is `.error .outOfBounds`,
and control is at the C runtime's routine `gg_asm_index_out_of_bounds`, entered as System V enters a
function; `Contract.Outcome` gives the caller's frame `R` back untouched and says nothing of the rest
of memory, so nothing of what `dst` holds at the panic, after the trips before it. The reservation is
16: the panic path's `sub rsp, 8` and `call`. The statement audit checks this shape exactly (the
Goose source's own line says which slice the function writes).

**Aliasing.** A read-write cell is exclusive and read-only cells are not (`CellDisjoint`), so `pre`'s
`∗` says that `dst`'s bytes overlap neither `src`'s nor the caller's frame: the theorem is about the
calls whose `dst` overlaps no other argument. That is what hiss's translation means (each slice a
value, `src` read as it was at the call), and what Goose's `distinct` promises (`dst: distinct u8[:]`,
spec §7.1, checked at every Goose call). The source does not write `distinct`, which goose v2026.6,
hiss 0.7.0+dev and goose-goose 24fd64d do not take, and Goose lets a `u8[:]` and a `const u8[:]`
overlap (§11.3), so a Goose program may call `xor_into` on overlapping slices; there, Goose (as the
code) xors byte by byte and may read a byte of `src` that an earlier trip wrote, which hiss's value
does not: this theorem says nothing about such a call.

**The proof** cuts the loop at its head, a cut for each number of trips done (`Cut.loop i` at
`gg_xor_into_1.L1`), and at the return (`Cut.done` at `gg_xor_into_1.L3`). At `.loop i`: `i <
dst.size`, `i ≤ src.size` (every trip so far passed its check), `r8` is `i` as a number, and memory
holds `dst` after `i` trips at `rdi` and `src` at `rdx`; the measure is the trips to go. In a trip,
`xrun` steps the bounds check and stops at the load of `src[i]`, whose bound it cannot see: the
check's branch condition gives `i < src.size` (`hb`), and `xrun` goes on. The load is X86WP's
`MemRd.of_bytesRO_in`, the `xor` to memory its `wpS_xor` with `MemRd.of_bytes_in` and
`MemWr.of_bytes_in` on the read-write bytes (the access from `WrOK rdi dst.size`); the stored bytes
are rewritten to `done dst src (i + 1)` (`bytes_trip`) before `xcut`, and `xsep` puts the pieces back
in the cut's order. Where the check fails, `i = src.size < dst.size`: `sub rsp, 8` and the `call`
reach the panic routine (`wpS_call_endH`), and hiss's function is `.error .outOfBounds`.
-/

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.XorInto

-- The code: the file that text/xor_into/MANIFEST lists, exactly as goose-goose emitted it, read when
-- this module is built by Graken's NASM code reader and, on each instruction's AT&T spelling, Kraken's
-- parser, which must agree; pinned by its SHA-256 and checked against the allowed instruction forms.
-- The file calls one function outside it, the C runtime's panic routine for an index out of bounds,
-- which only `asm_text_nasm_open` admits, and only as named here. Its `%line` line is an empty line
-- to the reader.
asm_text_nasm_open text from "../text/xor_into/MANIFEST" sha256 "d4d10846446cf81d0929811003191e0f134cf0be7b7ad3854c92ee19a3363980" allowed "../text/allowed-instructions.tsv" outside ["gg_asm_index_out_of_bounds"]

/-- The code the proof is about: the emitted file, as `asm_text_nasm_open` declared it. -/
abbrev code : Program := text.fn.xor_into

-- The same code as its blocks, at `gg_xor_into_1`, `.L1`, `.L3` and `.Lbounds`, for X86WP's tactics
-- to follow the jumps into; `blocks.code_eq` shows they are the file's program.
asm_blocks blocks of text.fn.xor_into

/-- The ghost values of a call: the two slices' elements, hiss's `Array UInt8`s. -/
structure Args where
  dst : Array UInt8
  src : Array UInt8

/-! ## hiss's `xor_into` -/

/-- One trip of hiss's loop, at index `j`, from the state `a`: its body as the `do` block binds it,
`dst[j]` read, then `src[j]`, then the store. -/
def trip (src a : Array UInt8) (j : Nat) : Hiss.Res (Array UInt8) := do
  let x ← Hiss.get a (0 + Int64.ofNat j)
  let y ← Hiss.get src (0 + Int64.ofNat j)
  Hiss.set a (0 + Int64.ofNat j) (x ^^^ y)

/-- `dst` after `i` trips: each of its first `i` bytes xored with `src`'s. -/
def done (dst src : Array UInt8) : Nat → Array UInt8
  | 0 => dst
  | i + 1 => (done dst src i).setIfInBounds i ((done dst src i)[i]! ^^^ src[i]!)

/-- hiss's `xor_into`: a fold of `trip` that may fail, over the trips' indices. -/
theorem xor_into_eq (dst src : Array UInt8) :
    Spec.XorInto.xor_into dst src =
      (List.range' 0 (Hiss.rangeCount 0 (Hiss.len dst))).foldlM (trip src) dst := by
  -- the body, as Lean elaborates hiss's `do` block, is `trip` whose result is yielded
  have h : (fun (_h0 : Nat) (__s : Array UInt8) => (do
        let __do_lift ← Hiss.get __s (0 + Int64.ofNat _h0)
        let __do_lift_1 ← Hiss.get src (0 + Int64.ofNat _h0)
        let __do_lift ← Hiss.set __s (0 + Int64.ofNat _h0) (__do_lift ^^^ __do_lift_1)
        pure (ForInStep.yield __do_lift) : Hiss.Res (ForInStep (Array UInt8)))) =
      fun a b => (fun c => ForInStep.yield ((fun _ _ c => c) a b c)) <$> trip src b a := by
    funext a b
    simp only [trip, map_bind]
    rfl
  unfold Spec.XorInto.xor_into
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [h, List.forIn_yield_eq_foldlM]
  simp

@[simp] theorem size_done (dst src : Array UInt8) (i : Nat) : (done dst src i).size = dst.size := by
  induction i with
  | zero => rfl
  | succ i ih => simp [done, ih]

/-- hiss's index of trip `j`, `0 + Int64.ofNat j`, is `j` below `2 ^ 63`. -/
theorem idx_toInt {j : Nat} (h : j < 2 ^ 63) : (0 + Int64.ofNat j).toInt = j := by
  rw [Int64.zero_add, Int64.toInt_ofNat_of_lt h]

/-- hiss's trip count, `Hiss.rangeCount 0 (Hiss.len a)`: the size, below `2 ^ 63`. -/
theorem rangeCount_len (a : Array UInt8) (h : a.size < 2 ^ 63) :
    Hiss.rangeCount 0 (Hiss.len a) = a.size := by
  unfold Hiss.rangeCount Hiss.len
  rw [Int64.toInt_ofNat_of_lt h]
  simp only [Int64.toInt_zero]
  split <;> omega

/-- A trip within both slices: `done` one trip further. -/
theorem trip_ok {dst src : Array UInt8} {i : Nat} (hd : i < dst.size) (hs : i < src.size)
    (h63 : i < 2 ^ 63) : trip src (done dst src i) i = .ok (done dst src (i + 1)) := by
  have hi := idx_toInt h63
  have h0 : 0 ≤ (0 + Int64.ofNat i).toInt := by omega
  have hn : (0 + Int64.ofNat i).toInt.toNat = i := by omega
  have hd' : (0 + Int64.ofNat i).toInt.toNat < (done dst src i).size := by rw [hn]; simpa using hd
  have hs' : (0 + Int64.ofNat i).toInt.toNat < src.size := by rw [hn]; exact hs
  unfold trip
  rw [Hiss.get_of_bounds _ _ h0 hd', Hiss.get_of_bounds _ _ h0 hs']
  simp only [Hiss.bind_ok]
  rw [Hiss.set_of_bounds _ _ _ h0 hd']
  have hdi : i < (done dst src i).size := by simpa using hd
  simp only [hn, done, Array.setIfInBounds, dite_eq_left hdi, getElem!_pos (done dst src i) i hdi,
    getElem!_pos src i hs]

/-- A trip at `src`'s end, within `dst`: hiss's `get` of `src` aborts. -/
theorem trip_err {dst src : Array UInt8} {i : Nat} (hd : i < dst.size) (hs : src.size ≤ i)
    (h63 : i < 2 ^ 63) : trip src (done dst src i) i = .error .outOfBounds := by
  have hi := idx_toInt h63
  have h0 : 0 ≤ (0 + Int64.ofNat i).toInt := by omega
  have hn : (0 + Int64.ofNat i).toInt.toNat = i := by omega
  have hd' : (0 + Int64.ofNat i).toInt.toNat < (done dst src i).size := by rw [hn]; simpa using hd
  unfold trip
  rw [Hiss.get_of_bounds _ _ h0 hd']
  simp only [Hiss.bind_ok]
  have hlt : ¬ ((0 + Int64.ofNat i).toInt.toNat < src.size) := by rw [hn]; omega
  have : Hiss.get src (0 + Int64.ofNat i) = .error .outOfBounds := by
    unfold Hiss.get
    simp only [h0, hlt, dite_true, dite_false]
  rw [this]
  rfl

/-- `k` trips within both slices: `done` after `k`. -/
theorem foldlM_ok {dst src : Array UInt8} {k : Nat} (hd : k ≤ dst.size) (hs : k ≤ src.size)
    (h63 : k ≤ 2 ^ 63) : (List.range' 0 k).foldlM (trip src) dst = .ok (done dst src k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_concat, List.foldlM_append, ih (by omega) (by omega) (by omega)]
    simp only [Hiss.bind_ok, List.foldlM_cons, List.foldlM_nil, Nat.zero_add, Nat.one_mul]
    rw [trip_ok (by omega) (by omega) (by omega)]
    rfl

/-- **hiss's `xor_into` where `src` is as long as `dst` at least**: `dst` with every byte xored. -/
theorem xor_into_ok {dst src : Array UInt8} (hs : dst.size ≤ src.size) (h63 : dst.size < 2 ^ 63) :
    Spec.XorInto.xor_into dst src = .ok (done dst src dst.size) := by
  rw [xor_into_eq, rangeCount_len _ h63]
  exact foldlM_ok (Nat.le_refl _) hs (by omega)

/-- **hiss's `xor_into` where `src` is shorter than `dst`**: the abort of `src`'s bounds check, at
trip `src.size`, after the trips before it. -/
theorem xor_into_short {dst src : Array UInt8} (hs : src.size < dst.size) (h63 : dst.size < 2 ^ 63) :
    Spec.XorInto.xor_into dst src = .error .outOfBounds := by
  rw [xor_into_eq, rangeCount_len _ h63]
  have e : List.range' 0 dst.size = (List.range' 0 src.size ++ [src.size]) ++
      List.range' (src.size + 1) (dst.size - (src.size + 1)) := by
    have e1 : List.range' 0 src.size ++ [src.size] = List.range' 0 (src.size + 1) := by
      rw [List.range'_concat]; simp
    have e2 := @List.range'_append_1 0 (src.size + 1) (dst.size - (src.size + 1))
    rw [Nat.zero_add] at e2
    rw [e1, e2]; congr 1; omega
  rw [e, List.foldlM_append, List.foldlM_append, foldlM_ok (by omega) (Nat.le_refl _) (by omega)]
  simp only [Hiss.bind_ok, List.foldlM_cons, List.foldlM_nil]
  rw [trip_err hs (Nat.le_refl _) (by omega)]
  rfl

/-! ## The bytes, the registers and the conditions -/

/-- The byte a load reads at offset `i` of a slice's bytes: element `i`. -/
theorem byte_at (a : Array UInt8) (i : Nat) (h : i < a.size) :
    wordOfBytes Width.W8 (List.take 1 (List.drop i (Slice.bytes a))) = a[i].toBitVec := by
  have hl : i < (Slice.bytes a).length := by simpa using h
  rw [List.drop_eq_getElem_cons hl, List.take_succ_cons, List.take_zero]
  have e := wordOfBytes_bytesW .W8 (Slice.bytes a)[i]
  rw [bytesW_W8, BitVec.extractLsb'_eq_self] at e
  rw [e]
  simp [Slice.bytes]

/-- A byte stored at offset `i` of a slice's bytes (X86WP's `replaceWindow`): the slice with element
`i` set. -/
theorem bytes_set (a : Array UInt8) (i : Nat) (b : UInt8) (h : i < a.size) :
    replaceWindow (Slice.bytes a) i 1 (bytesW Width.W8 b.toBitVec) = Slice.bytes (a.setIfInBounds i b) := by
  unfold replaceWindow Slice.bytes
  rw [Array.toList_setIfInBounds, List.map_set, List.set_eq_take_append_cons_drop,
    ite_eq_left (by simpa using h), bytesW_W8, BitVec.extractLsb'_eq_self]
  simp

/-- One trip as the code makes it, on the bytes of `dst` after `i` trips: the byte at offset `i`, xored
with `src`'s byte `i`, stored back. The bytes of `dst` after `i + 1` trips. -/
theorem bytes_trip (dst src : Array UInt8) (i : Nat) (hd : i < dst.size) (hs : i < src.size) :
    replaceWindow (Slice.bytes (done dst src i)) i 1 (bytesW Width.W8
      (wordOfBytes Width.W8 (List.take 1 (List.drop i (Slice.bytes (done dst src i)))) ^^^
        wordOfBytes Width.W8 (List.take 1 (List.drop i (Slice.bytes src))))) =
    Slice.bytes (done dst src (i + 1)) := by
  have hd' : i < (done dst src i).size := by simpa using hd
  rw [byte_at _ _ hd', byte_at _ _ hs, ← UInt8.toBitVec_xor, bytes_set _ _ _ hd']
  simp only [done, getElem!_pos (done dst src i) i hd', getElem!_pos src i hs]

/-- A length register, a Goose `i64` read as `args` reads it: the slice's size, below `2 ^ 63`, as a
number. -/
theorem len_toNat {r : BitVec 64} {n : Nat} (h : r.toInt = n) : r.toNat = n ∧ n < 2 ^ 63 := by
  have hr := r.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h
  split at h <;> omega

/-- The entry's `test rsi, rsi` and `jle .L3`: taken exactly for an empty `dst`. -/
theorem jle_taken {r : BitVec 64} {n : Nat} (h : r.toInt = n) : (r.msb || r == 0#64) = decide (n = 0) := by
  obtain ⟨hn, hlt⟩ := len_toNat h
  have hmsb : r.msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; omega
  rw [hmsb, Bool.false_or, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · rintro rfl; simpa using hn.symm
  · intro h0; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

/-- The back edge's `add r8, 1`, `cmp r8, rsi` and `jl .L1`, with `i` trips done before this one: taken
while a trip is left. -/
theorem jl_taken {d r : BitVec 64} {i n : Nat} (hd : d.toNat = i) (hr : r.toInt = n) (hi : i < n) :
    (d + 1#64).slt r = decide (i + 1 < n) := by
  obtain ⟨hn, hlt⟩ := len_toNat hr
  have h1 : (d + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : (d + 1#64).toInt = ((i + 1 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), h1]
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, h2, hr, decide_eq_true_iff]
  omega

/-- The 16 bytes below the return cell, as the panic path uses them: the 8 that `call` writes its
return address to, below the 8 that `sub rsp, 8` steps over. -/
theorem region16 (r : BitVec 64) :
    memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have := memRegion_split (r - 16#64) 8 8 (by decide)
  rwa [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at this

/-- `anyHeap` takes in what stands beside it: at an `ends` outcome, everything but the caller's frame
is `anyHeap`. -/
theorem anyHeap_absorb (P R : SepProp) : anyHeap ∗ (P ∗ R) ⊢ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

variable [XHost]

/-! ## The contract -/

/-- **`xor_into`'s contract**: `dst`'s bytes, read-write at the pointer in `rdi` and writable, and
`src`'s, read-only at the pointer in `rdx` and readable, apart from each other and from the caller's
frame (a read-write cell is exclusive); the lengths in `rsi` and `rcx`, as goose's `int64_t`, the
numbers of elements. Where it returns, hiss's `xor_into` succeeds and `dst` holds what it succeeds
with, `src` as it was; its one other outcome is the panic, where hiss's `xor_into` is
`.outOfBounds`: control at `gg_asm_index_out_of_bounds`, entered as System V enters a function. -/
def xorC : Contract Args where
  pre x t := (t.regs.rdi.toBitVec ↦ₛ Slice.bytes x.dst) ∗ (t.regs.rdx.toBitVec ↦ᵣ Slice.bytes x.src)
  args x t := t.regs.rsi.toBitVec.toInt = x.dst.size ∧ t.regs.rcx.toBitVec.toInt = x.src.size
  post x t _ := (∃∗ v, ⌜Spec.XorInto.xor_into x.dst x.src = .ok v⌝ ∗ (t.regs.rdi.toBitVec ↦ₛ Slice.bytes v)) ∗
    (t.regs.rdx.toBitVec ↦ᵣ Slice.bytes x.src)
  res x _ _ := ∃ v, Spec.XorInto.xor_into x.dst x.src = .ok v
  ends x _ pc s := Spec.XorInto.xor_into x.dst x.src = .error .outOfBounds ∧
    pc = Kraken.Labels.label! "gg_asm_index_out_of_bounds" ∧ Kraken.X64.Stack.EntryAligned s ∧ s.df = false
  acc x t := WrOK t.regs.rdi.toBitVec x.dst.size ∧ RdOK t.regs.rdx.toBitVec x.src.size

/-- The cuts: the entry, the loop's head with `i` trips done, and the return. -/
inductive Cut | entry | loop (i : Nat) | done

/-- The cut table. At `.loop i`: `i` trips done and one at least to go, every one of them within
`src`, the index `i` in `r8`, the lengths in `rsi` and `rcx`, `dst` after `i` trips at the entry's
`rdi` and `src` at the entry's `rdx`, the rest as the entry left it (the stack aligned and its 16 bytes
writable, for the panic path); the measure is the trips to go. At `.done`: every trip done, within
`src`, so `dst` holds hiss's value. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_xor_into_1" | .loop _ => "gg_xor_into_1.L1" | .done => "gg_xor_into_1.L3"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx ∧ xorC.args x s ∧ xorC.acc x s ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ Kraken.X64.Stack.EntryAligned s ∧ WrOK (s.regs.rsp.toBitVec - 16#64) 16
    | .loop i => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx ∧
        s.regs.rsi.toBitVec.toInt = x.dst.size ∧ s.regs.rcx.toBitVec.toInt = x.src.size ∧
        i < x.dst.size ∧ i ≤ x.src.size ∧ s.regs.r8.toBitVec.toNat = i ∧
        WrOK s.regs.rdi.toBitVec x.dst.size ∧ RdOK s.regs.rdx.toBitVec x.src.size ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ Kraken.X64.Stack.EntryAligned s ∧ WrOK (s.regs.rsp.toBitVec - 16#64) 16
    | .done => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rdx = t.regs.rdx ∧ x.dst.size ≤ x.src.size ∧ x.dst.size < 2 ^ 63 ∧
        RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (xorC.pre x t.noMem ∗ R))
    | .loop i => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗
          (((s.regs.rdi.toBitVec ↦ₛ Slice.bytes (done x.dst x.src i)) ∗
            (s.regs.rdx.toBitVec ↦ᵣ Slice.bytes x.src)) ∗ R))
    | .done => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗
          (((s.regs.rdi.toBitVec ↦ₛ Slice.bytes (done x.dst x.src x.dst.size)) ∗
            (s.regs.rdx.toBitVec ↦ᵣ Slice.bytes x.src)) ∗ R))
  meas
    | .entry => fun _ => x.dst.size + 2
    | .loop i => fun _ => x.dst.size - i + 1
    | .done => fun _ => 0

/-- A return: what the contract's outcome asks, from the memory, `dst` after all its trips, which is
hiss's value where `src` is as long as `dst` at least. -/
theorem xor_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hs : x.dst.size ≤ x.src.size) (h63 : x.dst.size < 2 ^ 63)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
      (((t.regs.rdi.toBitVec ↦ₛ Slice.bytes (done x.dst x.src x.dst.size)) ∗
        (t.regs.rdx.toBitVec ↦ᵣ Slice.bytes x.src)) ∗ R)) :
    xorC.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, xor_into_ok hs h63⟩⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono ?_ (SepProp.entails_refl _)))) hm
  -- `dst`'s bytes are what hiss's function succeeds with
  exact SepProp.sepConj_mono
    (Entails.sepExists_right _ (Entails.pure_right (xor_into_ok hs h63) (SepProp.entails_refl _)))
    (SepProp.entails_refl _)

/-! ## The regions -/

/-- The region of the entry: no trip for an empty `dst`, else into the loop's head, `.loop 0`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (xorC.Outcome 16 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, ⟨hsi, hci⟩, ⟨hwr, hrd⟩, hrs, hal, hwr16⟩ := hpre
  have hsi : s.regs.rsi.toBitVec.toInt = x.dst.size := hsi
  have hci : s.regs.rcx.toBitVec.toInt = x.src.size := hci
  have hwr : WrOK s.regs.rdi.toBitVec x.dst.size := hwr
  have hrd : RdOK s.regs.rdx.toBitVec x.src.size := hrd
  have hn63 := (len_toNat hsi).2
  xrun hk
  · -- an empty `dst`: no trip, the return
    rename_i hz
    rw [jle_taken hsi, decide_eq_true_iff] at hz
    xcut .done
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hdx, by omega, hn63, hrs⟩
    · have hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗
          (((t.regs.rdi.toBitVec ↦ₛ Slice.bytes x.dst) ∗ (t.regs.rdx.toBitVec ↦ᵣ Slice.bytes x.src)) ∗ R) := hm
      rw [← hdi, ← hdx] at hm
      rw [hz]
      exact hm
    · omega
  · -- a byte at least: into the loop, no trip done
    rename_i hne
    rw [jle_taken hsi, decide_eq_false_iff_not] at hne
    xcut (.loop 0)
    · exact ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hsi, hci, by omega, by omega, trivial, hwr, hrd, hrs, hal, hwr16⟩
    · have hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗
          (((t.regs.rdi.toBitVec ↦ₛ Slice.bytes x.dst) ∗ (t.regs.rdx.toBitVec ↦ᵣ Slice.bytes x.src)) ∗ R) := hm
      rw [← hdi, ← hdx] at hm
      exact hm
    · omega

/-- The region of the loop's head with `i` trips done: `src[i]`'s bounds check, then a trip (the load
of `src[i]`, the `xor` into `dst[i]`) and back to the head with `i + 1` done (a smaller measure) or the
return; or, the check failing at `i = src.size < dst.size`, the panic. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (xorC.Outcome 16 x R ra t) (.loop i) := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hsi, hci, hi, his, hr8, hwr, hrd, hrs, hal, hwr16⟩ := hpre
  -- for `omega`, in the side conditions of the load and the store
  have hlen : (Slice.bytes (done x.dst x.src i)).length = x.dst.size := by simp
  have hlen2 : (Slice.bytes x.src).length = x.src.size := by simp
  have hm63 := (len_toNat hci).2
  have hn63 := (len_toNat hsi).2
  have hcn : s.regs.rcx.toBitVec.toNat = x.src.size := (len_toNat hci).1
  -- `xrun` steps the check and stops at the load of `src[i]`, whose bound only the check gives
  xrun hk
  · -- the check passes, `i < src.size`: a trip
    rename_i hlt
    have hb : i < x.src.size := by
      rw [BitVec.ult_iff_lt, BitVec.lt_def, hr8, hcn] at hlt; exact hlt
    -- the bytes the `xor` stores are `dst` after `i + 1` trips; rewritten into the state before `xcut`
    have hstep : replaceWindow (Slice.bytes (done x.dst x.src i)) s.regs.r8.toBitVec.toNat 1
        (bytesW Width.W8
          (wordOfBytes Width.W8 (List.take 1 (List.drop s.regs.r8.toBitVec.toNat (Slice.bytes (done x.dst x.src i)))) ^^^
            wordOfBytes Width.W8 (List.take 1 (List.drop s.regs.r8.toBitVec.toNat (Slice.bytes x.src))))) =
        Slice.bytes (done x.dst x.src (i + 1)) := by
      rw [hr8]; exact bytes_trip _ _ _ hi hb
    xrun hk
    · -- a trip left: back to the head with `i + 1` done
      rename_i hlt2
      rw [jl_taken hr8 hsi hi, decide_eq_true_iff] at hlt2
      rw [hstep]
      xcut (.loop (i + 1))
      · refine ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hsi, hci, hlt2, hb, ?_, hwr, hrd, hrs, hal, hwr16⟩
        show (s.regs.r8.toBitVec + 1#64).toNat = i + 1
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · xsep hm
      · omega
    · -- the last trip: the return
      rename_i hge
      rw [jl_taken hr8 hsi hi, decide_eq_false_iff_not] at hge
      have hlast : i + 1 = x.dst.size := by omega
      rw [hstep]
      xcut .done
      · exact ⟨hsp, hsaved, hdf, hkept, hdi, hdx, by omega, hn63, hrs⟩
      · rw [hlast] at hm; xsep hm
      · omega
  · -- the check fails, `i = src.size < dst.size`: the call of the panic routine as an exit
    rename_i hge
    have hse : x.src.size ≤ i := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_lt, BitVec.lt_def, hr8, hcn] at hge; omega
    refine X86WP.Mech.wpS_call_endH (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
          (((s.regs.rdi.toBitVec ↦ₛ Slice.bytes (done x.dst x.src i)) ∗
            (s.regs.rdx.toBitVec ↦ᵣ Slice.bytes x.src)) ∗ R))
      (by xtgt) ?hP ?hend ?hw
    case hP =>
      show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - 8) 8 ∗ _
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega, region16]
      xentU
    case hend =>
      intro m' ra' hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨xor_into_short (by omega) hn63, Int64.ofBitVec_toBitVec _, ?_, hdf⟩, ?_⟩))
      · show ((s.regs.rsp.toBitVec - 8#64) - 8).toNat % 16 = 8
        simp only [Kraken.X64.Stack.EntryAligned] at hal
        bv_omega
      · exact SepProp.Satisfies.mono (SepProp.entails_trans (anyHeap_absorb _ _)
          (SepProp.entails_trans (anyHeap_absorb _ _) (anyHeap_absorb _ _))) hm'
    case hw =>
      show WrOK (s.regs.rsp.toBitVec - 8#64 - 8) 8
      xacc

/-- The region of the return: `nop` and `ret`, `dst` holding hiss's value, `src` given back. -/
theorem r_done {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (xorC.Outcome 16 x R ra t) .done := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hdx, hs, h63, hrs⟩ := hpre
  xrun hk
  xend
  refine xor_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hs h63 ?_
  rw [hsp, hdi, hdx] at hm
  exact hm

/-- **The emitted `xor_into` meets its contract** on every host that holds its code, at every
placement `k`: where `src` is as long as `dst` at least, it returns with `dst` holding hiss's value;
where it is shorter, it enters the panic routine, and hiss's `xor_into` is `.outOfBounds`. -/
theorem xor_into_meets_code {k : Nat} (hk : XInfixAt code k) :
    xorC.Meets 16 (Kraken.Labels.label! "gg_xor_into_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i | .done => r_done hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, hargs, hacc,
      hstk.ret (by decide), hal, hstk.2.within (by simp)⟩
    hmem

end GooseAsm.XorInto
