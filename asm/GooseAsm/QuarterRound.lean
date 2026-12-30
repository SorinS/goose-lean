import X86WP.Loop.Tactic
import X86WP.Rules.Window
import Kraken.X64.Parser
import AsmRead
import Graken.Nasm.AsmText
import GooseAsm.Spec.Chacha20
import GooseAsm.Blocks
import GooseAsm.Words

open Kraken.X64
open Kraken.X64.Parser

/-!
# `quarter_round`: ChaCha20's quarter round over a `u32[16]` by reference

`text/chacha20/chacha20.goose` is goose-goose B2.5's own ChaCha20 benchmark, its
`tests/bench/chacha20.goose` byte for byte. Its `quarter_round(x: u32[16]&, ia: i64, ib: i64, ic:
i64, id: i64)` reads four words of the state at the four indices, runs RFC 8439's quarter round on
them through the B1 steps (`qr_step`, `qr_b12`, `qr_d8`, `qr_b7`, `add32`), and writes the four results
back at the same indices. Two tools read that same file:

- goose-goose's assembly backend (B2.5, its default rules: no `--all`, and the same with
  `--leaves`) compiled it to `text/chacha20/quarter_round.asm`, its steps inlined. The state arrives
  as goose's C passes a reference to a `u32[16]`, a pointer in `rdi` (the header's `&64`, 64 bytes),
  the indices in `rsi`, `rdx`, `rcx` and `r8`. Each index's bounds check is the C's `gg_index`, an
  unsigned compare with the array's length 16 (so a negative index fails too), all four before any
  load, in the source's order; the stores have none, their indices being the loads':

  ```
  gg_quarter_round_2:  cmp rsi, 16              ; x[ia]'s bounds check
                       jae .Lbounds
                       ...                      ; x[ib]'s, x[ic]'s, x[id]'s
                       mov r9d, [rdi+rsi*4]     ; a = x[ia]; r10d, r11d, eax: b, c, d
                       ...
                       add r9d, r10d            ; a += b; d ^= a; d <<<= 16
                       xor eax, r9d
                       rol eax, 16
                       ...                      ; c += d; b ^= c; b <<<= 12; ...; b <<<= 7
                       mov [rdi+rsi*4], r9d     ; x[ia] = a; then x[ib], x[ic], x[id]
                       ...
                       ret
                       nop
  .Lbounds:            sub rsp, 8
                       call gg_asm_index_out_of_bounds
  ```

- hiss translated it to `GooseAsm/Spec/Chacha20.lean`. The state is its elements, an `Array UInt32`
  (hiss's type drops the length 16); the function may write it (a `&` reference), so hiss returns it:
  `quarter_round x ia ib ic id' : Hiss.Res (Array UInt32)`, four `Hiss.get`s, the steps and four
  `Hiss.set`s in the source's order, and `.error .outOfBounds` from the first `get` whose index is
  negative or not below the size.

**The contract** writes memory. The ghost is hiss's parameters: the state's elements and the four
`i64` indices. The state is one register, its pointer; `args` gives the array the 16 elements its type
`u32[16]` gives it (`x.size = 16`: the length is static, in no register, and Goose's type admits no
other), and each index its whole register. `pre` is the state's elements as read-write bytes at
`rdi`, each word little-endian (`Words.bytes`), `acc` makes its 64 bytes writable, and `post` gives
the elements hiss's function succeeds with: `∃∗ v, ⌜quarter_round x ia ib ic id' = .ok v⌝ ∗ rdi ↦ₛ
Words.bytes v`. `res` says the return happens where hiss's function succeeds; nothing is said of `rax`
(the function is `void`). `ends` is the panic outcome, as `xor_into`'s is: hiss's function is
`.error .outOfBounds`, and control is at the C runtime's `gg_asm_index_out_of_bounds`, entered as
System V enters a function. The reservation is 16: the panic path's `sub rsp, 8` and `call`. The
statement audit checks this shape exactly (the source's line gives `u32[16]&`, the header `&64`).

Two indices may be equal: the code, as hiss's function, reads all four words before it writes any, and
writes them in the same order, so the later write wins in both. A read-write cell is exclusive, so
`pre`'s `∗` keeps the state apart from the caller's frame, as `xor_into`'s `dst`.

**The proof** has one cut, the entry. `xrun` steps the four checks, each a way to the panic, and stops
at the first load, whose bound only the checks give: the branch conditions, `rsi <u 16` and the rest,
become bounds on the registers as numbers, and `xrun` steps the rest of the body to the `ret`. The
loads are X86WP's `MemRd.of_bytes_in` at offset `rsi * 4` of the state's bytes, which `off4` makes `4
*` hiss's index and `Words.word_at` element `i`; the stores its `MemWr.of_bytes_in`, four
`replaceWindow`s, which `bytes_qr` makes the state after the quarter round, `after`, from four
equations of the stored words with `qr`'s. Those close by rewriting alone: `qr_step_rot` and its kin
state hiss's steps as the code's rotations, their operands in the order X86WP writes the code's `add`
(source + destination) and `xor` (destination ^ source), so the two sides meet without a search for
commutations (`simp`'s ordered commutation timed out on the rotations' shifts). Where a check fails,
the call of the panic routine is an exit of the code (`wpS_call_endH`), and hiss's function is
`.outOfBounds` (`quarter_round_err`).
-/

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp

namespace GooseAsm.QuarterRound

-- The code: the files that text/chacha20/MANIFEST lists (the seven functions goose-goose B2.5
-- emitted for chacha20.goose), exactly as emitted, read when this module is built by Graken's NASM code
-- reader and, on each instruction's AT&T spelling, Kraken's parser, which must agree; pinned by its
-- SHA-256 and checked against the allowed instruction forms. The files call one function outside
-- them, the C runtime's panic routine for an index out of bounds, which only `asm_text_nasm_open`
-- admits, and only as named here. Their `%line` lines are empty lines to the reader.
asm_text_nasm_open text from "../text/chacha20/MANIFEST" sha256 "aabbb22e8d8e72742ba9140b550dc0ecd6c6d60f978b5f9ef98188e7bcf99519" allowed "../text/allowed-instructions.tsv" outside ["gg_asm_index_out_of_bounds"]

/-- The code the proof is about: quarter_round.asm, as `asm_text_nasm_open` declared it. -/
abbrev code : Program := text.fn.quarter_round

-- The same code as its two blocks, the second at `.Lbounds`, for X86WP's tactics to follow the
-- `jae`s into; `blocks.code_eq` shows they are the file's program.
asm_blocks blocks of text.fn.quarter_round

/-- The ghost values of a call: the state's elements, hiss's `Array UInt32`, and the four indices. -/
structure Args where
  x : Array UInt32
  ia : Int64
  ib : Int64
  ic : Int64
  id' : Int64

/-! ## hiss's `quarter_round` -/

open Spec.Chacha20 in
/-- The four words a quarter round writes back, from the four it reads, as hiss's `quarter_round`
binds them. -/
def qr (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let d1 := qr_step a b d
  let a1 := add32 a b
  let b1 := qr_b12 b c d1
  let c1 := add32 c d1
  let d2 := qr_d8 a1 b1 d1
  let a2 := add32 a1 b1
  let b2 := qr_b7 b1 c1 d2
  let c2 := add32 c1 d2
  (a2, b2, c2, d2)

/-- The state after a quarter round at indices `ia ib ic id`: the four words written back in order. -/
def after (x : Array UInt32) (ia ib ic id : Nat) : Array UInt32 :=
  let r := qr x[ia]! x[ib]! x[ic]! x[id]!
  (((x.setIfInBounds ia r.1).setIfInBounds ib r.2.1).setIfInBounds ic r.2.2.1).setIfInBounds id r.2.2.2

/-- An index within an array of `n` elements as hiss's `get` checks it (not negative, below the size)
is one below `n` as the code compares it, unsigned: its bits as a number. -/
theorem idx_iff (i : Int64) (n : Nat) (hn : n ≤ 2 ^ 63) :
    (0 ≤ i.toInt ∧ i.toInt.toNat < n) ↔ i.toBitVec.toNat < n := by
  have h := i.toBitVec.isLt
  rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- An index register below 16, scaled by 4 as the code addresses a 32-bit element: `4 *` hiss's
index. -/
theorem off4 {r : BitVec 64} {i : Int64} (hr : r = i.toBitVec) (h : r.toNat < 16) :
    (r * 4#64).toNat = 4 * i.toInt.toNat := by
  subst hr
  have e : i.toInt.toNat = i.toBitVec.toNat := by
    have := i.toBitVec.isLt
    rw [Int64.toInt, BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, e]; omega

/-- **hiss's `quarter_round` with every index in bounds**: the state after the quarter round. -/
theorem quarter_round_ok (x : Array UInt32) (ia ib ic id : Int64)
    (ha : 0 ≤ ia.toInt ∧ ia.toInt.toNat < x.size) (hb : 0 ≤ ib.toInt ∧ ib.toInt.toNat < x.size)
    (hc : 0 ≤ ic.toInt ∧ ic.toInt.toNat < x.size) (hd : 0 ≤ id.toInt ∧ id.toInt.toNat < x.size) :
    Spec.Chacha20.quarter_round x ia ib ic id =
      .ok (after x ia.toInt.toNat ib.toInt.toNat ic.toInt.toNat id.toInt.toNat) := by
  unfold Spec.Chacha20.quarter_round
  dsimp only
  rw [Hiss.get_of_bounds _ _ ha.1 ha.2, Hiss.get_of_bounds _ _ hb.1 hb.2, Hiss.get_of_bounds _ _ hc.1 hc.2,
    Hiss.get_of_bounds _ _ hd.1 hd.2]
  simp only [Hiss.bind_ok]
  rw [Hiss.set_of_bounds _ _ _ ha.1 ha.2]
  simp only [Hiss.bind_ok]
  rw [Hiss.set_of_bounds _ _ _ hb.1 (by simpa using hb.2)]
  simp only [Hiss.bind_ok]
  rw [Hiss.set_of_bounds _ _ _ hc.1 (by simpa using hc.2)]
  simp only [Hiss.bind_ok]
  rw [Hiss.set_of_bounds _ _ _ hd.1 (by simpa using hd.2)]
  simp only [Hiss.bind_ok, after, qr, Array.setIfInBounds, Array.size_set, ha.2, hb.2, hc.2, hd.2,
    dite_true, getElem!_pos x ia.toInt.toNat ha.2, getElem!_pos x ib.toInt.toNat hb.2,
    getElem!_pos x ic.toInt.toNat hc.2, getElem!_pos x id.toInt.toNat hd.2]
  rfl

/-- hiss's `get` at an index out of bounds: the abort. -/
theorem get_err {x : Array UInt32} {i : Int64} (h : ¬ (0 ≤ i.toInt ∧ i.toInt.toNat < x.size)) :
    Hiss.get x i = .error .outOfBounds := by
  unfold Hiss.get
  by_cases h1 : 0 ≤ i.toInt
  · have h2 : ¬ i.toInt.toNat < x.size := fun h2 => h ⟨h1, h2⟩
    rw [dite_eq_left h1, dite_eq_right h2]
  · rw [dite_eq_right h1]

/-- **hiss's `quarter_round` with an index out of bounds**: the abort of the first `get` that fails. -/
theorem quarter_round_err (x : Array UInt32) (ia ib ic id : Int64)
    (h : ¬ ((0 ≤ ia.toInt ∧ ia.toInt.toNat < x.size) ∧ (0 ≤ ib.toInt ∧ ib.toInt.toNat < x.size) ∧
      (0 ≤ ic.toInt ∧ ic.toInt.toNat < x.size) ∧ (0 ≤ id.toInt ∧ id.toInt.toNat < x.size))) :
    Spec.Chacha20.quarter_round x ia ib ic id = .error .outOfBounds := by
  unfold Spec.Chacha20.quarter_round
  dsimp only
  by_cases ha : 0 ≤ ia.toInt ∧ ia.toInt.toNat < x.size
  · rw [Hiss.get_of_bounds _ _ ha.1 ha.2]
    simp only [Hiss.bind_ok]
    by_cases hb : 0 ≤ ib.toInt ∧ ib.toInt.toNat < x.size
    · rw [Hiss.get_of_bounds _ _ hb.1 hb.2]
      simp only [Hiss.bind_ok]
      by_cases hc : 0 ≤ ic.toInt ∧ ic.toInt.toNat < x.size
      · rw [Hiss.get_of_bounds _ _ hc.1 hc.2]
        simp only [Hiss.bind_ok]
        have hd : ¬ (0 ≤ id.toInt ∧ id.toInt.toNat < x.size) := fun hd => h ⟨ha, hb, hc, hd⟩
        rw [get_err hd]; rfl
      · rw [get_err hc]; rfl
    · rw [get_err hb]; rfl
  · rw [get_err ha]; rfl

/-! ## The steps as bit vectors -/

/-- hiss's steps as the code computes them: each a 32-bit rotation, its operands in the order X86WP
writes the code's `add` (source + destination) and `xor` (destination ^ source), from hiss's own simp
lemmas, which turn its `shl` and `shr` into native shifts. -/
theorem qr_step_rot (a b d : UInt32) :
    (Spec.Chacha20.qr_step a b d).toBitVec = (d.toBitVec ^^^ (b.toBitVec + a.toBitVec)).rotateLeft 16 := by
  simp [Spec.Chacha20.qr_step, BitVec.rotateLeft_def, BitVec.add_comm]

theorem qr_b12_rot (b c d : UInt32) :
    (Spec.Chacha20.qr_b12 b c d).toBitVec = (b.toBitVec ^^^ (d.toBitVec + c.toBitVec)).rotateLeft 12 := by
  simp [Spec.Chacha20.qr_b12, BitVec.rotateLeft_def, BitVec.add_comm]

theorem qr_d8_rot (a b d : UInt32) :
    (Spec.Chacha20.qr_d8 a b d).toBitVec = (d.toBitVec ^^^ (b.toBitVec + a.toBitVec)).rotateLeft 8 := by
  simp [Spec.Chacha20.qr_d8, BitVec.rotateLeft_def, BitVec.add_comm]

theorem qr_b7_rot (b c d : UInt32) :
    (Spec.Chacha20.qr_b7 b c d).toBitVec = (b.toBitVec ^^^ (d.toBitVec + c.toBitVec)).rotateLeft 7 := by
  simp [Spec.Chacha20.qr_b7, BitVec.rotateLeft_def, BitVec.add_comm]

theorem add32_rot (a b : UInt32) : (Spec.Chacha20.add32 a b).toBitVec = b.toBitVec + a.toBitVec := by
  simp [Spec.Chacha20.add32, BitVec.add_comm]

/-- The four stores of the code, at the indices' offsets, with the words that `qr` gives: the state
after the quarter round. -/
theorem bytes_qr {x : Array UInt32} {ia ib ic id : Nat} (hs : x.size = 16) (ha : ia < 16) (hb : ib < 16)
    (hc : ic < 16) (hd : id < 16) {va vb vc vd : BitVec 32}
    (hva : va = (qr x[ia]! x[ib]! x[ic]! x[id]!).1.toBitVec)
    (hvb : vb = (qr x[ia]! x[ib]! x[ic]! x[id]!).2.1.toBitVec)
    (hvc : vc = (qr x[ia]! x[ib]! x[ic]! x[id]!).2.2.1.toBitVec)
    (hvd : vd = (qr x[ia]! x[ib]! x[ic]! x[id]!).2.2.2.toBitVec) :
    replaceWindow (replaceWindow (replaceWindow (replaceWindow (Words.bytes x) (4 * ia) 4 (bytesW .W32 va))
      (4 * ib) 4 (bytesW .W32 vb)) (4 * ic) 4 (bytesW .W32 vc)) (4 * id) 4 (bytesW .W32 vd) =
    Words.bytes (after x ia ib ic id) := by
  subst hva hvb hvc hvd
  rw [Words.bytes_set _ _ _ (by omega), Words.bytes_set _ _ _ (by simp; omega),
    Words.bytes_set _ _ _ (by simp; omega), Words.bytes_set _ _ _ (by simp; omega)]
  rfl

/-! ## The contract -/

variable [XHost]

/-- **`quarter_round`'s contract**: the state's 64 bytes, read-write at the pointer in `rdi` and
writable, apart from the caller's frame (a read-write cell is exclusive); its 16 elements, as its type
gives them; the indices in `rsi`, `rdx`, `rcx` and `r8`, whole. Where it returns, hiss's
`quarter_round` succeeds and the state holds what it succeeds with; its one other outcome is the
panic, where hiss's `quarter_round` is `.outOfBounds`: control at `gg_asm_index_out_of_bounds`,
entered as System V enters a function. -/
def qrC : Contract Args where
  pre x t := t.regs.rdi.toBitVec ↦ₛ Words.bytes x.x
  args x t := x.x.size = 16 ∧ t.regs.rsi.toBitVec = x.ia.toBitVec ∧ t.regs.rdx.toBitVec = x.ib.toBitVec ∧
    t.regs.rcx.toBitVec = x.ic.toBitVec ∧ t.regs.r8.toBitVec = x.id'.toBitVec
  post x t _ := ∃∗ v, ⌜Spec.Chacha20.quarter_round x.x x.ia x.ib x.ic x.id' = .ok v⌝ ∗
    (t.regs.rdi.toBitVec ↦ₛ Words.bytes v)
  res x _ _ := ∃ v, Spec.Chacha20.quarter_round x.x x.ia x.ib x.ic x.id' = .ok v
  ends x _ pc s := Spec.Chacha20.quarter_round x.x x.ia x.ib x.ic x.id' = .error .outOfBounds ∧
    pc = Kraken.Labels.label! "gg_asm_index_out_of_bounds" ∧ Kraken.X64.Stack.EntryAligned s ∧ s.df = false
  acc _ t := WrOK t.regs.rdi.toBitVec 64

/-- The one cut, the entry: the whole function is straight-line code, with four ways to the panic. -/
inductive Cut | entry

/-- The cut table: at the entry, what the call gives, the stack aligned and its 16 bytes writable for
the panic path. -/
def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "gg_quarter_round_2"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rdi = t.regs.rdi ∧ qrC.args x s ∧ qrC.acc x s ∧
        RdOK s.regs.rsp.toBitVec 8 ∧ Kraken.X64.Stack.EntryAligned s ∧ WrOK (s.regs.rsp.toBitVec - 16#64) 16
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (qrC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64

omit [XHost] in
/-- The 16 bytes below the return cell, as the panic path uses them: the 8 that `call` writes its
return address to, below the 8 that `sub rsp, 8` steps over. -/
theorem region16 (r : BitVec 64) :
    memRegion (r - 16#64) 16 = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
  have := memRegion_split (r - 16#64) 8 8 (by decide)
  rwa [show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega] at this

omit [XHost] in
/-- `anyHeap` takes in what stands beside it: at an `ends` outcome, everything but the caller's frame
is `anyHeap`. -/
theorem anyHeap_absorb (P R : SepProp) : anyHeap ∗ (P ∗ R) ⊢ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc]
  exact SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)

/-- A return: what the contract's outcome asks, from the memory, the state hiss's function succeeds
with. -/
theorem qr_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {v : Array UInt32}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hv : Spec.Chacha20.quarter_round x.x x.ia x.ib x.ic x.id' = .ok v)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗
      ((t.regs.rdi.toBitVec ↦ₛ Words.bytes v) ∗ R)) :
    qrC.Outcome 16 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, hv⟩⟩
  apply sysv_ret_mem (by lia)
  refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
    (SepProp.sepConj_mono (SepProp.entails_refl _) (SepProp.sepConj_mono ?_ (SepProp.entails_refl _)))) hm
  exact Entails.sepExists_right _ (Entails.pure_right hv (SepProp.entails_refl _))

/-- The region of the entry, the whole function: the four bounds checks, each a way to the panic; the
loads, the quarter round and the stores; and the return. -/
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (qrC.Outcome 16 x R ra t) .entry := by
  have hk : XInfixAt blocks.code k := blocks.code_eq ▸ hk
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨hsz, ha, hb, hc, hd⟩, hwr, hrs, hal, hwr16⟩ := hpre
  have hwr : WrOK s.regs.rdi.toBitVec 64 := hwr
  -- the state's bytes at this state's `rdi`, where the loads' and stores' addresses are computed
  rw [show qrC.pre x t.noMem = (s.regs.rdi.toBitVec ↦ₛ Words.bytes x.x) by rw [hdi]; rfl]
  -- for `omega`, in the side conditions of the loads and the stores
  have hlen : (Words.bytes x.x).length = 64 := by simp [hsz]
  -- `xrun` steps the four checks and stops at the first load, whose bound only the checks give
  xrun hk
  · -- every check passes: the four indices below 16 as numbers, and in bounds as hiss checks them
    rename_i h1 h2 h3 h4
    have h1 : s.regs.rsi.toBitVec.toNat < 16 := by simpa [BitVec.ult_iff_lt, BitVec.lt_def] using h1
    have h2 : s.regs.rdx.toBitVec.toNat < 16 := by simpa [BitVec.ult_iff_lt, BitVec.lt_def] using h2
    have h3 : s.regs.rcx.toBitVec.toNat < 16 := by simpa [BitVec.ult_iff_lt, BitVec.lt_def] using h3
    have h4 : s.regs.r8.toBitVec.toNat < 16 := by simpa [BitVec.ult_iff_lt, BitVec.lt_def] using h4
    have ia' := (idx_iff x.ia 16 (by decide)).mpr (by rw [← ha]; exact h1)
    have ib' := (idx_iff x.ib 16 (by decide)).mpr (by rw [← hb]; exact h2)
    have ic' := (idx_iff x.ic 16 (by decide)).mpr (by rw [← hc]; exact h3)
    have id' := (idx_iff x.id' 16 (by decide)).mpr (by rw [← hd]; exact h4)
    -- the loads, the quarter round, the stores and the `ret`
    xrun hk
    xend
    -- the memory: each offset `4 *` hiss's index, each load its element, the four stores the
    -- state after the quarter round, from the four stored words' equations (left as goals)
    rw [off4 ha h1, off4 hb h2, off4 hc h3, off4 hd h4,
      Words.word_at _ _ (by omega), Words.word_at _ _ (by omega), Words.word_at _ _ (by omega),
      Words.word_at _ _ (by omega)] at hm
    rw [bytes_qr hsz (by omega) (by omega) (by omega) (by omega)] at hm
    · refine qr_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        (quarter_round_ok _ _ _ _ _ (by rw [hsz]; exact ia') (by rw [hsz]; exact ib')
          (by rw [hsz]; exact ic') (by rw [hsz]; exact id')) ?_
      rw [hsp, hdi] at hm
      xsep hm
    -- each stored word is `qr`'s, hiss's steps as the code's rotations
    all_goals
      simp only [qr, qr_step_rot, qr_b12_rot, qr_d8_rot, qr_b7_rot, add32_rot,
        getElem!_pos x.x x.ia.toInt.toNat (by omega), getElem!_pos x.x x.ib.toInt.toNat (by omega),
        getElem!_pos x.x x.ic.toInt.toNat (by omega), getElem!_pos x.x x.id'.toInt.toNat (by omega)]
  -- a check fails: the call of the panic routine as an exit, and hiss's `quarter_round` aborts
  all_goals
    rename_i hge
    have herr : Spec.Chacha20.quarter_round x.x x.ia x.ib x.ic x.id' = .error .outOfBounds := by
      apply quarter_round_err
      rintro ⟨ha', hb', hc', hd'⟩
      rw [hsz, idx_iff _ _ (by decide)] at ha' hb' hc' hd'
      rw [← ha] at ha'; rw [← hb] at hb'; rw [← hc] at hc'; rw [← hd] at hd'
      simp only [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat] at hge
      omega
    refine X86WP.Mech.wpS_call_endH (F := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ ((s.regs.rdi.toBitVec ↦ₛ Words.bytes x.x) ∗ R))
      (by xtgt) ?hP ?hend ?hw
    case hP =>
      show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64 - 8) 8 ∗ _
      rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by bv_omega, region16]
      xentU
    case hend =>
      intro m' ra' hm'
      refine Runs.done (Or.inl (Or.inr ⟨⟨herr, Int64.ofBitVec_toBitVec _, ?_, hdf⟩, ?_⟩))
      · show ((s.regs.rsp.toBitVec - 8#64) - 8).toNat % 16 = 8
        simp only [Kraken.X64.Stack.EntryAligned] at hal
        bv_omega
      · exact SepProp.Satisfies.mono (SepProp.entails_trans (anyHeap_absorb _ _)
          (SepProp.entails_trans (anyHeap_absorb _ _) (anyHeap_absorb _ _))) hm'
    case hw =>
      show WrOK (s.regs.rsp.toBitVec - 8#64 - 8) 8
      xacc

/-- **The emitted `quarter_round` meets its contract** on every host that holds its code, at every
placement `k`: where every index is in bounds, it returns with the state holding hiss's value; where
one is not, it enters the panic routine, and hiss's `quarter_round` is `.outOfBounds`. -/
theorem quarter_round_meets_code {k : Nat} (hk : XInfixAt code k) :
    qrC.Meets 16 (Kraken.Labels.label! "gg_quarter_round_2") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, hargs, hacc,
      hstk.ret (by decide), hal, hstk.2.within (by simp)⟩
    hmem

end GooseAsm.QuarterRound
