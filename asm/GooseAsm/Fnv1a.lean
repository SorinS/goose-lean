import X86WP.Loop.Tactic
import X86WP.Rules.Window
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.Fnv1a
import GooseAsm.Blocks
import GooseAsm.Slice

open Kraken.X64
open Kraken.X64.Parser

/-!
# `fnv1a`: a loop over memory

`text/fnv1a/fnv1a.goose` hashes a byte slice with FNV-1a, `for b in data { h = (h ^ b) * PRIME; }`
from the offset basis: a loop that reads each byte of its argument's memory once. Two tools read that
same file:

- goose-goose's assembly backend (B2.6, with `--all`: its loop rule keeps a loop over memory in C)
  compiled it to `text/fnv1a/fnv1a.asm`. The slice arrives as goose's C passes a `gg_slice { void
  *data; int64_t len; }`, the pointer in `rdi` and the length in `rsi`; the loop counts an index up in
  `rdx`, rotated, its test at the bottom and a copy before it, both signed, as the C's `int64_t` is.
  The FNV prime, a 64-bit constant no immediate holds, is loaded into `r8` once, before the loop (B2.6
  hoists a loop's wide constants into registers):

  ```
  gg_fnv1a_1:  mov rax, -3750763034362895579    ; h = the offset basis, 0xcbf29ce484222325
                  xor edx, edx                     ; i = 0
                  mov r8, 1099511628211            ; the FNV prime, 0x100000001b3, for every trip
                  test rsi, rsi                    ; no byte at all for a length of 0
                  jle .L3
  .L1:            movzx r9d, byte [rdi+rdx]        ; b = data[i]
                  xor rax, r9                      ; h ^ b
                  imul rax, r8                     ; (h ^ b) * PRIME
                  add rdx, 1                       ; one byte fewer to go
                  cmp rdx, rsi
                  jl .L1
  .L3:            ret
  ```

- hiss translated it to `GooseAsm/Spec/Fnv1a.lean`: the slice is its elements, an `Array UInt8`, and
  the loop a `for b in data` over that array in `Id.run do`, the hash a `let mut`. Lean's own lemma
  (`Array.forIn_pure_yield_eq_foldl`) makes it a fold, `fnv1a_eq`: `step` over the bytes, from the
  offset basis; `prefixHash a i` is the fold over the first `i`, the state after `i` trips.

**The contract** reads memory: the caller's slice, a pointer and a length in registers, its bytes
where the pointer points. `args` says the length register, read as goose's `int64_t` length
(`toInt`), is the number of elements: so the length is not negative and below `2 ^ 63`, and the
code's signed tests are the spec's count. `pre` is the elements as read-only bytes at `rdi` (`rdi ↦ᵣ
Slice.bytes data`), `acc` makes them readable (`RdOK rdi data.size`), and `post` gives the same bytes
back. Nothing is written: a read-only cell has no store rule, `acc` grants no write, and the stack
reservation is 0. `res` is hiss's `fnv1a` of the elements in `rax`. The statement audit checks this
shape exactly (`checkArgs`, `checkMemory` in `Statements.lean`).

**The proof** cuts the loop at its head, a cut for each number of trips done (`Cut.loop i` at
`gg_fnv1a_1.L1`), as `hash_rounds` does, and also at the return (`Cut.done` at
`gg_fnv1a_1.L3`). At `.loop i`: `i < size`, `rdx` is `i` as a number, `rax` is `prefixHash data i`,
`r8` the prime, `rsi` the length, `rdi` the entry's pointer, and what the entry gave (`rsp`, the
callee-saved registers, the direction flag) kept; the memory is the slice's bytes at `rdi`; the measure
the trips to go. The entry puts the prime in `r8`, and no trip writes it, so each trip's `imul` reads
the prime from the cut. In a trip, `movzx` reads byte `i`: X86WP's `MemRd.of_bytesRO_in` (`X86WP.Rules.Window`, an
`@[xside]` lemma `xrun` tries by itself once imported) finds it in the read-only bytes, at offset
`rdx`, with `i + 1 ≤ length` from the cut's facts (`hlen` puts the bytes' length in the context for
`omega`), and the value is `wordOfBytes .W8` of the one byte there, element `i` (`byte_at`).

Two cares of the kernel: the trip's new `rax`, `(h ^ b) * r8`, `r8` the prime, is rewritten to its
spec form `prefixHash data (i + 1)` (`hstep`) before `xcut`, and the return is a cut of its own. Without
them the elaborator took a second over the loop region and Lean's kernel, checking it, minutes and
gigabytes (with `debug.skipKernelTC` the proof checked at once): at `xcut`, whose `dsimp` restates the
cut's facts of the record after the trip as facts of its fields, and at a `ret` stepped straight
after the trip, on that record. The kernel most likely unfolds the product's arithmetic where it
compares the record with the cut's state, before it reduces the projections; with `rax` rewritten,
it meets `prefixHash`, which does not unfold, and both checks take no time.
-/

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.Fnv1a

-- The code: the file that text/fnv1a/MANIFEST lists, exactly as goose-goose emitted it, read when
-- this module is built by Graken's NASM code reader and, on each instruction's AT&T spelling, Kraken's
-- parser, which must agree; pinned by its SHA-256 and checked against the allowed instruction forms.
-- Its `%line` line is an empty line to the reader.

asm_text_nasm text from "../text/fnv1a/MANIFEST" sha256 "bd1ca2bd6068c215787018ad1c397b6d4fc63d31e7a5a96da294a78f8e42afe7" allowed "../text/allowed-instructions.tsv"

/-- The code the proof is about: the emitted file, as `asm_text_nasm` declared it. -/
abbrev code : Program := text.fn.fnv1a

-- The same code as its three blocks, at `gg_fnv1a_1`, `.L1` and `.L3`, for X86WP's tactics to
-- follow the jumps into; `blocks.code_eq` shows they are the file's program.
asm_blocks blocks of text.fn.fnv1a

/-- The ghost values of a call: the slice's elements, hiss's `Array UInt8`. -/
structure Args where
  data : Array UInt8

variable [XHost]

/-- **`fnv1a`'s contract**: the slice's bytes, read-only at the pointer in `rdi` and readable, given
back unchanged; the length in `rsi`, as goose's `int64_t`, the number of elements; hiss's `fnv1a` of
them in `rax`. -/
def fnvC : Contract Args where
  pre x t := t.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data
  args x t := t.regs.rsi.toBitVec.toInt = x.data.size
  post x t _ := t.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data
  res x _ s := s.regs.rax.toBitVec = (Spec.Fnv1a.fnv1a x.data).toBitVec
  acc x t := RdOK t.regs.rdi.toBitVec x.data.size

theorem fnvC_pre (x : Args) (t : MachineData) :
    fnvC.pre x t = (t.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data) := rfl

theorem fnvC_post (x : Args) (t s : MachineData) :
    fnvC.post x t s = (t.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data) := rfl

/-- FNV-1a's offset basis and prime, the constants of hiss's translation. -/
abbrev basis : UInt64 := 0xcbf29ce484222325
abbrev prime : UInt64 := 0x100000001b3

/-- One trip of the loop's body, as hiss's translation writes it: the byte xored in, the product by the
prime. -/
def step (h : UInt64) (b : UInt8) : UInt64 := (h ^^^ (Hiss.cast b : UInt64)) * prime

/-- The hash of the slice's first `i` bytes: the state after `i` trips. -/
def prefixHash (a : Array UInt8) (i : Nat) : UInt64 := (a.toList.take i).foldl step basis

omit [XHost] in
/-- hiss's `fnv1a`: the fold of `step` over the slice's bytes, from the offset basis. -/
theorem fnv1a_eq (a : Array UInt8) : Spec.Fnv1a.fnv1a a = a.toList.foldl step basis := by
  unfold Spec.Fnv1a.fnv1a
  simp only [Array.forIn_pure_yield_eq_foldl, Array.foldl_toList, Id.run_pure, Id.run_bind]
  rfl

omit [XHost] in
/-- No trip: the offset basis. -/
theorem prefixHash_zero (a : Array UInt8) : prefixHash a 0 = basis := by
  simp [prefixHash]

omit [XHost] in
/-- One trip more: `step` of the next byte. -/
theorem prefixHash_succ (a : Array UInt8) (i : Nat) (h : i < a.size) :
    prefixHash a (i + 1) = step (prefixHash a i) a[i] := by
  unfold prefixHash
  rw [List.take_succ_eq_append_getElem (by simpa using h), List.foldl_append]
  simp

omit [XHost] in
/-- Every trip: hiss's `fnv1a`. -/
theorem prefixHash_size (a : Array UInt8) : prefixHash a a.size = Spec.Fnv1a.fnv1a a := by
  rw [fnv1a_eq, prefixHash, ← Array.length_toList, List.take_length]

omit [XHost] in
/-- One trip, as the code computes it: `xor` with the byte, zero-extended, then `imul` by the prime. -/
theorem step_toBitVec (h : UInt64) (b : UInt8) :
    (step h b).toBitVec = (h.toBitVec ^^^ b.toBitVec.setWidth 64) * 1099511628211#64 := by
  simp [step, Hiss.cast_u8_u64_eq]

omit [XHost] in
/-- The byte `movzx` reads at offset `i` of the slice's bytes: element `i`. -/
theorem byte_at (a : Array UInt8) (i : Nat) (h : i < a.size) :
    wordOfBytes Width.W8 (List.take 1 (List.drop i (Slice.bytes a))) = a[i].toBitVec := by
  have hl : i < (Slice.bytes a).length := by simpa using h
  rw [List.drop_eq_getElem_cons hl, List.take_succ_cons, List.take_zero]
  have e := wordOfBytes_bytesW .W8 (Slice.bytes a)[i]
  rw [bytesW_W8, BitVec.extractLsb'_eq_self] at e
  rw [e]
  simp [Slice.bytes]

omit [XHost] in
/-- The length register, a Goose `i64` read as `args` reads it: the slice's size, below `2 ^ 63`, as a
number. -/
theorem len_toNat {r : BitVec 64} {n : Nat} (h : r.toInt = n) : r.toNat = n ∧ n < 2 ^ 63 := by
  have hr := r.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h
  split at h <;> omega

omit [XHost] in
/-- The entry's `test rsi, rsi` and `jle .L3`: taken exactly for an empty slice. -/
theorem jle_taken {r : BitVec 64} {n : Nat} (h : r.toInt = n) : (r.msb || r == 0#64) = decide (n = 0) := by
  obtain ⟨hn, hlt⟩ := len_toNat h
  have hmsb : r.msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; omega
  rw [hmsb, Bool.false_or, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · rintro rfl; simpa using hn.symm
  · intro h0; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

omit [XHost] in
/-- The back edge's `add rdx, 1`, `cmp rdx, rsi` and `jl .L1`, with `i` trips done before this one:
taken while a trip is left. -/
theorem jl_taken {d r : BitVec 64} {i n : Nat} (hd : d.toNat = i) (hr : r.toInt = n) (hi : i < n) :
    (d + 1#64).slt r = decide (i + 1 < n) := by
  obtain ⟨hn, hlt⟩ := len_toNat hr
  have h1 : (d + 1#64).toNat = i + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : (d + 1#64).toInt = ((i + 1 : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), h1]
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, h2, hr, decide_eq_true_iff]
  omega

/-- The cuts: the entry, the loop's head with `i` trips done, and the return. -/
inductive Cut | entry | loop (i : Nat) | done

/-- The cut table. At `.loop i`: `i` trips done and one at least to go, the index `i` in `rdx`, the
hash of the first `i` bytes in `rax`, the prime in `r8`, the length in `rsi`, the slice's bytes at the
entry's `rdi`, the rest as the entry left it; the measure is the trips to go. At `.done`: hiss's value
in `rax`. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_fnv1a_1" | .loop _ => "gg_fnv1a_1.L1" | .done => "gg_fnv1a_1.L3"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ fnvC.args x s ∧ fnvC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop i => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rsi.toBitVec.toInt = x.data.size ∧
        i < x.data.size ∧ s.regs.rdx.toBitVec.toNat = i ∧
        s.regs.rax.toBitVec = (prefixHash x.data i).toBitVec ∧ s.regs.r8.toBitVec = 1099511628211#64 ∧
        RdOK s.regs.rdi.toBitVec x.data.size ∧ RdOK s.regs.rsp.toBitVec 8
    | .done => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ s.regs.rax.toBitVec = (Spec.Fnv1a.fnv1a x.data).toBitVec ∧
        RdOK s.regs.rsp.toBitVec 8
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (fnvC.pre x t.noMem ∗ R))
    | .loop _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((s.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data) ∗ R))
    | .done => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((s.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data) ∗ R))
  meas
    | .entry => fun _ => x.data.size + 2
    | .loop i => fun _ => x.data.size - i + 1
    | .done => fun _ => 0

/-- A return: what the contract's outcome asks, from the result and the memory. -/
theorem fnv_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = (Spec.Fnv1a.fnv1a x.data).toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data) ∗ R)) :
    fnvC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by lia)
  rw [fnvC_post, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-- The region of the entry: no trip for an empty slice, else into the loop's head, `.loop 0`. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (fnvC.Outcome 0 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hrd, hrs⟩ := hpre
  have hsi : s.regs.rsi.toBitVec.toInt = x.data.size := hsi
  have hrd : RdOK s.regs.rdi.toBitVec x.data.size := hrd
  xrun hk
  · -- an empty slice: no trip, the offset basis is hiss's value
    rename_i hz
    rw [jle_taken hsi, decide_eq_true_iff] at hz
    xcut .done
    · refine ⟨hsp, hsaved, hdf, hkept, hdi, ?_, hrs⟩
      show 14695981039346656037#64 = (Spec.Fnv1a.fnv1a x.data).toBitVec
      rw [← prefixHash_size, hz, prefixHash_zero]
      rfl
    · have hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data) ∗ R) := hm
      rw [← hdi] at hm
      exact hm
    · omega
  · -- a byte at least: into the loop, no trip done
    rename_i hne
    rw [jle_taken hsi, decide_eq_false_iff_not] at hne
    xcut (.loop 0)
    · refine ⟨hsp, hsaved, hdf, hkept, hdi, hsi, by omega, trivial, ?_, trivial, hrd, hrs⟩
      show 14695981039346656037#64 = (prefixHash x.data 0).toBitVec
      rw [prefixHash_zero]
      rfl
    · have hm : m ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rdi.toBitVec ↦ᵣ Slice.bytes x.data) ∗ R) := hm
      rw [← hdi] at hm
      exact hm
    · omega

/-- The region of the loop's head with `i` trips done: one trip, reading byte `i`, then back to the head
with `i + 1` done (a smaller measure), or, the index at the length, the return with hiss's value. -/
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (i : Nat) :
    (cuts x R ra t).Region (fnvC.Outcome 0 x R ra t) (.loop i) := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hi, hdx, hax, hr8, hrd, hrs⟩ := hpre
  -- for `omega`, in the read's side condition `i + 1 ≤ (Slice.bytes x.data).length`
  have hlen : (Slice.bytes x.data).length = x.data.size := Slice.length_bytes x.data
  have hn := (len_toNat hsi).2
  -- the trip's new `rax`, as the code computes it, the product by `r8`, which holds the prime, is hiss's
  -- state after `i + 1` trips; rewritten into the state before `xcut`, so that the kernel never unfolds
  -- the product by the prime
  have hstep : (s.regs.rax.toBitVec ^^^ BitVec.setWidth 64 (BitVec.setWidth 32
      (wordOfBytes Width.W8 (List.take 1 (List.drop s.regs.rdx.toBitVec.toNat (Slice.bytes x.data)))))) *
        s.regs.r8.toBitVec = (prefixHash x.data (i + 1)).toBitVec := by
    rw [prefixHash_succ _ _ hi, step_toBitVec, hax, hdx, hr8, byte_at _ _ hi,
      BitVec.setWidth_setWidth (by decide)]
  xrun hk
  · -- a trip left: back to the head with `i + 1` done
    rename_i hlt
    rw [jl_taken hdx hsi hi, decide_eq_true_iff] at hlt
    rw [hstep]
    xcut (.loop (i + 1))
    · refine ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hlt, ?_, rfl, hr8, hrd, hrs⟩
      show (s.regs.rdx.toBitVec + 1#64).toNat = i + 1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · exact hm
    · omega
  · -- the last trip: hiss's value
    rename_i hge
    rw [jl_taken hdx hsi hi, decide_eq_false_iff_not] at hge
    have hlast : i + 1 = x.data.size := by omega
    rw [hstep]
    xcut .done
    · refine ⟨hsp, hsaved, hdf, hkept, hdi, ?_, hrs⟩
      rw [hlast, prefixHash_size]
    · exact hm
    · omega

/-- The region of the return: `ret` with hiss's value in `rax`, the bytes given back. -/
theorem r_done {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (fnvC.Outcome 0 x R ra t) .done := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hax, hrs⟩ := hpre
  xrun hk
  xend
  refine fnv_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hax ?_
  rw [hsp, hdi] at hm
  exact hm

/-- **The emitted `fnv1a` meets its contract** on every host that holds its code, at every placement
`k`. -/
theorem fnv1a_meets_code {k : Nat} (hk : XInfixAt code k) :
    fnvC.Meets 0 (Kraken.Labels.label! "gg_fnv1a_1") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop i => r_loop hk x R ra t i | .done => r_done hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide)⟩
    hmem

end GooseAsm.Fnv1a
