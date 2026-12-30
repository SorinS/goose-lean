# goose-lean/asm

Assembly proofs for goose-goose's code, on Graken (github.com/SorinS/goose-graken,
pinned at 741adb5): Kraken's x86-64 semantics with Doppio's program logic X86WP
and its readers, copied with attribution into a fork of our own, Graken's
own reader of NASM text, which takes goose-goose's `%line` lines since 572d501,
and its byte check of linked programs (A5) since 138a55b. And routines proved
against contracts. Its own Lake project (Lean 4.37.1),
separate from goose-lean's metatheory, which keeps its no-dependency rule.
hiss's Lean library is a dependency, from the dev branch of our fork
(github.com/SorinS/hiss, 0.7.0 with our unmerged fixes, `0.7.0+dev`): the
specifications are that hiss's translations of the Goose sources.

```bash
lake build              # Kraken, X86WP, AsmRead, Graken's NASM code reader, hiss, and the proofs in GooseAsm/
```

One Goose source goes two ways, and the assembly between them is read by
each tool that needs it:

1. hiss translates the Goose source to Lean: the specification, in
   `GooseAsm/Spec/`.
2. goose-goose compiles the same source to x86-64 assembly in NASM syntax:
   `text/<name>/<function>.asm`, a file for each function it takes.
3. Graken reads that file when the proof's module builds: `asm_text_nasm`,
   pinned by the MANIFEST's SHA-256. Its NASM code reader gives each line's
   instruction, Kraken's own parser must give the same term for the line's
   AT&T spelling, and AsmRead's checker admits only the forms the allowed
   list marks `allowed`.
4. X86WP's rules step through that program in Kraken's semantics, and the
   theorem says it meets a System V contract whose result is the
   specification.
5. goose-asm, the assembler written in Goose, assembles the same file, and
   `link/` checks the program that links it against Goose's own code. No
   nasm is needed: goose-asm's objects are nasm's byte for byte, and nasm
   can stand in through `ASM_NASM` where someone wants it. With
   goose-asm 0.4.0's `-g --cfi` (CMake's flags, from `ASM_NASMFLAGS` when
   the package is first configured) each object also carries a DWARF line
   table, into the Goose source that the file's `%line` lines name, and an
   `.eh_frame` entry for its function, so debuggers, profilers and
   unwinders walk through the proved code as through the C around it.
6. Graken's byte check (A5) reads the program that links them
   (`link/bytecheck.sh`): from each proved function's symbol, its bytes
   decode to exactly the instructions its theorem is about, each label where
   the proof puts it, and every call outside its file lands on that
   function's symbol, so that neither the assembler nor the linker is
   trusted.

nasm encodes every line of the seventeen files as written (the twelve the
theorems are about, and the other five of `text/chacha20`): Doppio's decoder,
as the pinned Graken extends it, reads each line's bytes, from nasm 3.02 at
its default optimization and at `-O0`, back as the instruction the reader
gives, and nasm 2.14.02 and goose-asm write the same bytes. A call of a function
outside its file (a panic routine) is `e8` and a placeholder that the
object leaves to the linker: its one
relocation, `R_X86_64_PC32` against that function with addend -4, makes the
linked displacement the function's address less the next instruction's,
which is the call the reader gives. The byte check (`link/`, below) reads the
linked program itself, where the linker has filled the placeholder, and
requires the call to land on the panic routine's symbol.

- `text/`: the assembly the proofs are about, in NASM syntax. Each
  `MANIFEST` pins its files by SHA-256, and `allowed-instructions.tsv` is
  Graken's list of instruction forms (its
  `tools/asmread/allowed-instructions.tsv`, SHA-256
  `fdeefa23a4098075187e1a64d06c69e4cecc89dd186006f4109abc0ad5af27d1`): a
  file may use only the forms marked `allowed`.
- `GooseAsm/Add3.lean`: `add3(a) = a + 3`, hand-written, the first routine
  through the pipeline. `asm_text_nasm` reads `text/add3.asm` when the
  module builds, and the proof steps through that file's own program
  (`text.fn.add3`), so there is no second copy of the code.
  `add3_meets_code` proves it meets its contract (SysV: no memory,
  `rax = a + 3`, callee-saved registers kept).
- `GooseAsm/QrStep.lean`: the first routine goose-goose emitted. One Goose
  source, `text/qr_step/qr_step.goose` (a step of ChaCha20's quarter round on
  `u32`), read by two tools: goose-goose's assembly backend compiled it to
  `text/qr_step/qr_step.asm`, four instructions (`lea`, `xor`, `rol`, `ret`,
  as clang -O2 compiles the same function), and hiss translated it to
  `GooseAsm/Spec/QrStep.lean`. `qr_step_meets_code` proves the emitted code
  returns hiss's `qr_step` in `rax`, assuming only the low halves of the
  argument registers, as SysV allows: the code does not extend them, and its
  32-bit results depend only on the low halves.
- `GooseAsm/WellKnownPort.lean`, `GooseAsm/ClampI16.lean` and
  `GooseAsm/AbsdiffU32.lean`: B2.1's proof pilot, three functions with
  control flow that goose-goose's eligibility rules move to assembly (not
  only with `--all`; since B2.4 each on its own, `--leaves`, as
  `text/regen.sh` writes every file), each from its own
  `text/<name>/<name>.goose`, as qr_step is:
  - `well_known_port(port: u16) -> bool`, `port < 1024`: `xor eax, eax`,
    `cmp edi, 1024`, `setb al`, `ret`, a comparison kept as a value.
    `well_known_port_meets_code`: hiss's `well_known_port` is the low 8 bits
    of `rax`, 0 or 1.
  - `clamp_i16(x: i16, lo: i16, hi: i16) -> i16`, two early returns: `cmp
    edi, edx`, `cmovle edx, edi`, `cmp edi, esi`, `cmovl edx, esi`, `mov eax,
    edx`, `ret`, two selects. `clamp_i16_meets_code`: hiss's `clamp_i16` is
    the low 16 bits of `rax`.
  - `absdiff_u32(a: u32, b: u32) -> u32`, `|a - b|`: both differences, then
    `cmp edi, esi` and `cmovb eax, edx`. `absdiff_u32_meets_code`: hiss's
    `absdiff_u32` is in `rax`, zero-extended, from the low halves of `rdi`
    and `rsi`.

  Each contract assumes of an argument, and promises of the result, the
  bits goose-goose's README table gives. An 8- or 16-bit argument arrives
  extended to 32 bits as its type is, zero-extended for `u16`
  (`rdi.toBitVec.setWidth 32 = port.toBitVec.setWidth 32`) and sign-extended
  for `i16` (`= x.toBitVec.signExtend 32`), with nothing assumed above bit
  31: the narrow-args convention, which clang's and GCC's callers follow at
  every call site and clang's callees rely on, but the written psABI does
  not give, so it is an explicit assumption of these contracts. The code
  compares the whole 32-bit registers: that is where the proofs need the
  bits above the argument's type. A 32-bit argument is its low half alone,
  a 32-bit result is zero-extended, an 8- or 16-bit result is its low 8 or
  16 bits, and a `bool` is 0 or 1 in the low byte, as C passes a
  `uint8_t`.
- `GooseAsm/GridCell.lean` and `GooseAsm/GridCellAt.lean`: B2.2's proof
  pilot, a division with its panic path, and since B2.4 an inlined call
  tree, from one source, `text/grid_cell/grid_cell.goose`, which
  goose-goose compiles to `grid_cell.asm` and `grid_cell_at.asm` (`//
  regen.sh: --all`: B2.2's rule kept `grid_cell_at` in C, B2.4 writes both
  with `--leaves` too, the same):
  - `grid_cell(i: u32, width: u32) -> u32`, `(i / width) << 16 | i %
    width`: `test esi, esi` and `je .Lpanic`, then one `div esi` for both
    the quotient and the remainder, `shl` and `or`; at `.Lpanic`, `sub rsp,
    8` and `call gg_asm_division_by_zero`, the C runtime's panic routine.
    One `nop` before the `ret` and fifteen after it are goose-goose's
    padding (the `ret` does not end at a multiple of 16 bytes, and the cold
    panic path starts at one): X86WP steps through the first (`wpS_nop`),
    and no path runs the others.
    hiss translates the function to a `Hiss.Res UInt32`, `.error
    .divByZero` for a zero width. `grid_cell_meets_code`, with no
    precondition on the width: the code returns hiss's value in `rax`,
    zero-extended, where hiss's `grid_cell` succeeds, and where it is
    `.divByZero`, control reaches the panic routine and does not come back
    to the caller: the contract's `ends`, the panic outcome below.
  - `grid_cell_at(i: u32, width: u32, origin: u32) -> u32`, `grid_cell(i,
    width) + origin`: since B2.4 goose-goose inlines a callee its C
    compilers would inline (one call site, a few nodes), so the file holds
    no call. `mov r8, rdx` keeps `origin` where grid_cell's code, now its
    own, leaves it; then that code, `test`, `je .Lpanic`, `mov`, `xor`,
    `div`, `shl`, `or`; then `add eax, r8d` and `ret`; and grid_cell's
    panic path at its own `.Lpanic` (`gg_grid_cell_at_2.Lpanic`).
    `grid_cell_at_meets_code` steps through the whole tree as
    `grid_cell_meets_code` steps through `grid_cell`, with GridCell's lemmas
    about hiss's `grid_cell` (`grid_cell_ok`, `grid_cell_zero`): the return
    is hiss's `grid_cell_at`, its `grid_cell` plus `origin`, and a zero width
    is the same panic outcome, hiss's `grid_cell_at` failing as its
    `grid_cell` does. Its statement is of the same shape as
    `grid_cell_meets_code`'s, reservation 16. Until B2.4 (dce818b, with
    `--all`) the function called `grid_cell`, and its theorem went through
    `grid_cell_meets_code` at the call by X86WP's call rule (`wpS_callHe`),
    the callee's placement a second hypothesis (`{k k' : Nat} (hk : XInfixAt
    code k) (hk' : XInfixAt GridCell.code k')`). No theorem makes a call
    now: the audit's checks of a callee's placement (below) are kept for the
    next one. No contract of C code is assumed.

  **The panic outcome.** A function that divides can abort, and hiss
  translates it to a `Hiss.Res` (an `Except` whose error is the abort). Its
  contract's `res` is `∃ v, spec x.i x.width = .ok v ∧ rax = v`, zero-extended:
  the return is where hiss's function succeeds, with what it succeeds with.
  Its `ends` is exactly

  ```lean
  ends x _ pc s := spec x.i x.width = .error .divByZero ∧
    pc = Kraken.Labels.label! "gg_asm_division_by_zero" ∧ Kraken.X64.Stack.EntryAligned s ∧ s.df = false
  ```

  hiss's function is the abort the routine stands for, and control is at
  the routine's entry, entered as System V enters a function: by a call
  from a stack aligned to 16 (`EntryAligned`: 8 below a multiple of 16),
  the direction flag clear; `Contract.Outcome` adds that the caller's frame
  `R` is untouched beside whatever else memory holds. The routine takes no
  argument: it is `void gg_asm_division_by_zero(void) {
  gg_fail("division by zero"); }`, which goose-goose's C defines beside its
  runtime, the call its own `gg_udiv` and `gg_umod` make on a zero
  divisor, so the C's message is inside it. The theorem stops at the
  routine's entry (X86WP's `wpS_call_endH`, a call that is an exit of the
  code): every input either returns or reaches it, and which is hiss's
  `Res`. That the routine prints the message and exits, so never returns,
  is the C runtime's, not proved here; the link test checks it.
- `GooseAsm/HashRounds.lean`: B2.4's proof pilot, a loop, and since B2.6
  two. The source, `text/hash_rounds/hash_rounds.goose`, advances `h` by `n`
  rounds of `h * 31 + 7` with `for i in 0..n`, a loop whose body never reads
  its binding (`// regen.sh: --all`: until B2.6 goose-goose's loop rule kept
  the loop in C, which the C compilers close, unroll or vectorize; B2.6's
  takes it, and `--leaves` writes the same file). B2.6 unrolls a short
  counted loop eight times and folds the copies: eight rounds are one
  product and one sum, `r * 31^8 + 7 * (31^8 - 1) / 30`, whose two 64-bit
  constants it hoists into registers. So the code is two loops, each
  counted down to 0 as B2.4 lays a loop out, rotated, its test at the
  bottom and a copy before it: `mov rax, rsi`, `mov r8, 199007908736`, `mov
  r9, 852891037441`, `test rdi, rdi`, `je .L1`; `mov rdx, rdi`, `and rdx,
  7`, `shr rdi, 3`, `test rdx, rdx`, `je .L3`; at `.L4` a round left over,
  `mov rsi, rax`, `shl rsi, 5`, `sub rsi, rax`, `lea rax, [rsi+7]`, then
  `add rdx, -1` and `jne .L4`, the add's flags the test; at `.L3` `test rdi,
  rdi`, `je .L1`; at `.L6` a turn of eight rounds, `imul rax, r9`, `add rax,
  r8`, then `add rdi, -1` and `jne .L6`; at `.L1`, `ret`. hiss translates
  the loop to a `for` over Lean's legacy range `[0 : n.toNat - 0]` in
  `Id.run do`. `hash_rounds_meets_code`: hiss's `hash_rounds` is in `rax`,
  the arguments in the whole of `rdi` and `rsi`. Each loop is cut at its
  head, a cut for each number of trips done: `Cut.rem j` at
  `gg_hash_rounds_1.L4`, `j` of the `N % 8` rounds left over done (`N` is
  `n` as a number), and `Cut.unr q` at `gg_hash_rounds_1.L6`, `q` of the `N
  / 8` turns done; and the return, `Cut.done` at `.L1`. X86WP's fixpoint
  asks of each cut's region only that every run from it returns or reaches
  a cut with a smaller measure, so the proof is four regions, the entry's,
  each head's and the return's, and no induction of its own. At `.rem j`:
  `j < N % 8`, `rdx` is `N % 8 - j` and `rdi` is `N / 8` as numbers, `rax`
  is the round repeated `j` times (`Nat.repeat`); at `.unr q`: `q < N / 8`,
  `rdi` is `N / 8 - q`, `rax` is the round repeated `8 * q + N % 8` times;
  at both, `r8` and `r9` hold the two constants; at every cut the entry's
  `rsp`, callee-saved registers and direction flag are kept. The measure is
  `N + 3` at the entry, `N % 8 - j + N / 8 + 2` at `.rem j`, `N / 8 - q + 1`
  at `.unr q`, 0 at `.done`. The composition lemma, `round8`, makes eight
  rounds the code's product and sum. The section below takes the proof as
  the template for later loop proofs, its part on an unrolled loop what
  the second loop added.
- `GooseAsm/Fnv1a.lean`: the first loop over memory. The source,
  `text/fnv1a/fnv1a.goose`, hashes a `const u8[:]` with FNV-1a, `for b in
  data { h = (h ^ b) * 0x100000001b3; }` from the offset basis (`// regen.sh:
  --all`, as `hash_rounds`). goose-goose passes the slice as goose's C passes
  a `gg_slice { void *data; int64_t len; }`, the pointer in `rdi` and the
  length in `rsi`, and counts an index up in `rdx`, both tests signed as the
  `int64_t` is: `mov rax, <basis>`, `xor edx, edx`, `mov r8, <prime>` (in
  the loop until B2.6, which hoists a loop's 64-bit constants), `test rsi,
  rsi`, `jle .L3`; at `.L1` `movzx r9d, byte [rdi+rdx]`, `xor rax, r9`,
  `imul rax, r8`, `add rdx, 1`, `cmp rdx, rsi`, `jl .L1`; at `.L3` `ret`.
  hiss translates the slice to its elements, an `Array UInt8`, and the loop
  to a `for b in data` over that array in `Id.run do`, which Lean's
  `Array.forIn_pure_yield_eq_foldl` makes a fold (`fnv1a_eq`).
  `fnv1a_meets_code`: hiss's `fnv1a` of the slice's elements is in `rax`.
  Its contract is the first to read memory (the shape the audit now knows,
  below): `args` reads the length register as goose's `int64_t`, `toInt =
  data.size`; `pre` is the elements as read-only bytes at `rdi`, `rdi ↦ᵣ
  Slice.bytes data`; `acc` makes them readable, `RdOK rdi data.size`; `post`
  gives the same bytes back; the reservation is 0. Nothing is written: a
  read-only cell has no store rule, and `acc` grants no write. The loop is cut
  at its head, a cut per trip done, and at its return; at `.loop i`, `rdx` is
  `i`, `rax` the fold over the first `i` bytes (`prefixHash`), `r8` the
  prime, and the memory the slice's bytes at `rdi` (the template's memory
  part, below).
- `GooseAsm/XorInto.lean`: the first loop that writes memory. The source,
  `text/xor_into/xor_into.goose`, xors one byte slice into another, `for i
  in 0..dst.len { dst[i] = dst[i] ^ src[i]; }`, as ChaCha20 xors its
  keystream into the message (`// regen.sh: --all`, as `hash_rounds`).
  goose-goose passes the two slices as goose's C passes two `gg_slice`s,
  `dst` in `rdi` and `rsi`, `src` in `rdx` and `rcx`, counts an index up in
  `r8`, and keeps `src[i]`'s bounds check, the C's `gg_index`, an unsigned
  compare: `xor r8d, r8d`, `test rsi, rsi`, `jle .L3`; at `.L1` `cmp r8,
  rcx`, `jae .Lbounds`, `movzx r9d, byte [rdx+r8]`, `xor [rdi+r8], r9b` (the
  load and the store of `dst[i]` in one instruction), `add r8, 1`, `cmp r8,
  rsi`, `jl .L1`; at `.L3` `nop`, `ret` and fifteen `nop`s; at `.Lbounds`
  `sub rsp, 8` and `call gg_asm_index_out_of_bounds`, the C runtime's routine
  for an index out of bounds. `dst[i]`'s two checks (the store's and the
  load's) are not there: the index is below `dst`'s length by the loop's own
  bound, so the first of the C's checks that can fail is `src[i]`'s too.
  hiss translates `dst`, which the function may write (`u8[:]`, not `const
  u8[:]`), to a `let mut` that it returns: `xor_into dst src : Hiss.Res
  (Array UInt8)`, `dst` after the loop, its `for` in `Res`, `.error
  .outOfBounds` from the `get` of `src` at `src.size`. `xor_into_meets_code`,
  with no precondition on the lengths: where `src` is as long as `dst` at
  least, the code returns and `dst` holds what hiss's `xor_into` succeeds
  with; where it is shorter, control reaches the panic routine, and hiss's
  `xor_into` is `.outOfBounds`. Its contract is the first to write memory
  (the audit's shape below): `pre` is `dst`'s elements as read-write bytes
  at `rdi` and `src`'s as read-only bytes at `rdx`, `(rdi ↦ₛ Slice.bytes dst)
  ∗ (rdx ↦ᵣ Slice.bytes src)`; `acc` makes the first writable, `WrOK rdi
  dst.size`, and the second readable; `post` gives `src`'s bytes back and
  `dst`'s as hiss's value, `∃∗ v, ⌜xor_into dst src = .ok v⌝ ∗ (rdi ↦ₛ
  Slice.bytes v)`; `res` is the success alone, `∃ v, xor_into dst src = .ok
  v`, nothing of `rax`; `ends` is the panic outcome at
  `gg_asm_index_out_of_bounds`, for `.outOfBounds`, and, as every `ends`,
  says nothing of memory but the caller's frame: what `dst` holds at the
  panic (its bytes before `src`'s end xored, as the C leaves them) is not
  stated. The reservation is 16, for the panic path's call. The loop is cut
  at its head, a cut per trip done, and at its return (the template's
  writing part, below).

  **Aliasing.** A read-write cell is exclusive, read-only cells are not
  (X86WP's `CellDisjoint`), so `pre`'s `∗` makes `dst`'s bytes apart from
  `src`'s and from the caller's frame: the theorem covers the calls whose
  `dst` overlaps no other argument. That is what hiss's translation means,
  each slice a value and `src` read as it was at the call, and what Goose's
  `distinct` promises (`dst: distinct u8[:]`, goose's spec §7.1, checked at
  every Goose call: goose v2026.7-109 refuses `xor_into(buf[1..5],
  buf[0..4])` with it). The source cannot say `distinct` yet: goose v2026.6,
  hiss 0.7.0+dev and goose-goose 24fd64d refuse it. Without it Goose lets a
  `u8[:]` and a `const u8[:]` share storage (§11.3), and on overlapping
  slices Goose, as the code, xors byte by byte and may read a byte of `src`
  that an earlier trip wrote: `xor_into(buf[1..5], buf[0..4])` on `1 2 3 4 5`
  leaves `1 3 0 4 1`, where hiss's value would leave `1 3 1 7 1`. The theorem
  says nothing of such a call, and hiss's translation is not its meaning.
- `GooseAsm/QuarterRound.lean`: B2.5's pilot, ChaCha20's quarter round over
  its state, a `u32[16]` by reference, as goose-goose ships it. The source,
  `text/chacha20/chacha20.goose`, is goose-goose's own ChaCha20 benchmark
  (`tests/bench/chacha20.goose` at 24fd64d, byte for byte), whose seven
  functions B2.5 moves to assembly with its default rules (and the same with
  `--leaves`): `chacha_block`, `quarter_round`, and the B1 steps `qr_step`,
  `qr_b12`, `qr_d8`, `qr_b7` and `add32`, one MANIFEST. `quarter_round(x:
  u32[16]&, ia: i64, ib: i64, ic: i64, id: i64)` reads four words of the
  state, runs RFC 8439's quarter round on them through the steps, and writes
  the four back at the same indices. The state arrives as goose's C passes a
  reference to a `u32[16]`, a pointer to its 64 bytes in `rdi` (the header's
  `&64`), the indices in `rsi`, `rdx`, `rcx` and `r8`. goose-goose keeps
  each index's bounds check, the C's `gg_index`, an unsigned compare with the
  length 16 (a negative index fails too), all four before the first load:
  `cmp rsi, 16` and `jae .Lbounds`, three times more; then `mov r9d,
  [rdi+rsi*4]` and three more loads, the quarter round with its steps
  inlined (twelve instructions: `add`, `xor`, `rol` by 16, 12, 8 and 7), the
  four stores `mov [rdi+rsi*4], r9d` and the rest, and `ret`; at
  `.Lbounds`, `sub rsp, 8` and `call gg_asm_index_out_of_bounds`. hiss
  translates the state to an `Array UInt32` (its type drops the length 16)
  that the function returns, as a `&` reference it may write:
  `quarter_round x ia ib ic id' : Hiss.Res (Array UInt32)`, four `Hiss.get`s
  and four `Hiss.set`s in the source's order, `.error .outOfBounds` from the
  first `get` whose index is negative or not below the size.
  `quarter_round_meets_code`, with no precondition on the indices: where
  each is in bounds, the code returns and the state holds what hiss's
  `quarter_round` succeeds with; where one is not, control reaches the panic
  routine, and hiss's `quarter_round` is `.outOfBounds`. Its contract is the
  audit's shape for an array by reference (below): `pre` is the state's
  elements as read-write bytes at `rdi`, each word little-endian, `rdi ↦ₛ
  Words.bytes x`; `args` gives the array the 16 elements of its type, `x.size
  = 16` (the length is static, in no register, and Goose's type admits no
  other), and each index its whole register; `acc` is `WrOK rdi 64`; `post`
  is `∃∗ v, ⌜quarter_round x ia ib ic id' = .ok v⌝ ∗ (rdi ↦ₛ Words.bytes v)`;
  `res` the success; `ends` the panic outcome at
  `gg_asm_index_out_of_bounds`; the reservation 16. Two indices may be equal:
  the code, as hiss's function, reads all four words before it writes any,
  and writes them in the source's order, so the later write wins in both.
  The proof is one region (the template's array part, below).
- `GooseAsm/ChachaBlock.lean`: ChaCha20's block function, the function B2.5
  ships by default with its loop in assembly (whole program C+asm as fast as C
  alone, B2.5's milestone): `chacha_block(state: u32[16]&, out: u32[16]&)`,
  ten double rounds of a copy of the state, then each word of out the round's
  word plus the state's. `text/chacha20/chacha_block.asm` is 175 instructions:
  six `push`es and `sub rsp, 56`, a 104-byte frame; the two pointers to slots;
  the sixteen words into fifteen registers and a slot (word 11); the trip
  count 10 in a slot; at `.L1` the double round (eight quarter rounds of
  twelve instructions, word 2 spilled to a slot, word 11 shuttled through
  `r8`), `dec qword [rsp+16]`, `jne .L1`; then sixteen loads of the state
  through its slot pointer, adds and stores to out; at `.Lret`, `add rsp, 56`,
  six `pop`s, `ret`. hiss translates it to `chacha_block state out : Hiss.Res
  (Array UInt32 × Array UInt32)`: both references returned, `state` unchanged
  (hiss returns every `&` parameter). `chacha_block_ok`: for sixteen words
  each, hiss's value is `(state, fin (Nat.repeat dr 10 state) state out 16)`,
  `dr` a double round, eight of `QuarterRound`'s `after`, `fin` the final
  loop's out. `chacha_block_meets_code`, with no precondition: the code
  returns, the state as it was and out hiss's words. Its contract is the
  audit's shape for two arrays by reference (below): `pre` both arrays'
  bytes read-write at `rdi` and `rsi`, `args` sixteen words each, `acc` both
  writable, `post` each array's part of hiss's value, `∃∗ v, ⌜chacha_block
  state out = .ok v⌝ ∗ (rdi ↦ₛ Words.bytes v.1)` and the same with `rsi` and
  `v.2`, `res` the success, `ends` `False` (no panic: the indices are
  constants), the reservation 104. The proof's three regions are the
  template's frame part (below); the module builds in about 50 seconds on an
  idle machine, the loop's region most of it (`maxHeartbeats` 4,000,000).
- `GooseAsm/Gen.lean`: `xgen p`, a tactic: in a `wpS` goal, every register the
  code computed becomes a fresh variable `p_<reg>` with its equation, so that
  a long run of instructions can be stepped in pieces (`xstep n`) over small
  terms.
- `GooseAsm/Words.lean`: `Words.bytes`, the elements of an array of `u32` as
  the little-endian bytes of each word (`Words.word`, four `extractLsb'`s), and
  the 32-bit load (`word_at`, element `i` at offset `4 * i`) and store
  (`bytes_set`, `setIfInBounds` at `i`) on them.
- `GooseAsm/Slice.lean`: `Slice.bytes`, the elements of a `u8` slice as the
  bytes a points-to assertion holds, which a contract with a slice argument
  and the audit both name.
- `GooseAsm/Div.lean`: hiss's `/` and `%` of `u32`s (`Hiss.div`,
  `Hiss.emod`) as `BitVec`'s unsigned division and remainder of the bits,
  what `div` leaves in `eax` and `edx` (X86WP's `wpS_divl_hi0`), for a
  divisor that is not zero, and `.divByZero` for one that is.
- `GooseAsm/Range.lean`: hiss's `for` over a range as a repetition. Lean's
  own lemmas take the `for` to a fold over `List.range'`
  (`Std.Legacy.Range.forIn_eq_forIn_range'`, `List.forIn_pure_yield_eq_foldl`);
  `foldl_const` takes a fold that never reads its elements to `Nat.repeat`
  of its step, and `foldl_range'_succ` a fold that does to the fold one
  element shorter and the step at the next index: the two forms a loop
  invariant states.
- `GooseAsm/Blocks.lean`: `asm_blocks NAME of CODE` declares the blocks of a
  file's code, cut before each label, and `NAME.code_eq : CODE = NAME.code`,
  which the kernel checks by unfolding: X86WP's `xrun` follows a jump only
  into a block that starts with its label (`.Lpanic`, a loop's `.L1` and
`.L3`), so a proof
  steps through the blocks while its statement names the file's own
  program.
- `GooseAsm/Flags.lean`: the lemmas between X86WP's flags and hiss's
  comparisons, for every proof of code that compares. X86WP's normaliser
  already turns the condition that a `setcc`, `cmovcc` or `jcc` reads after
  `cmp` into `ult`, `slt`, `sle` or `==` of bit vectors of the operand's
  width. Flags.lean adds the rest of the way: the comparisons of zero- and
  sign-extended values as the comparisons of the narrow values
  (`ult_setWidth`, `ule_setWidth`, `slt_signExtend`, `sle_signExtend`, the
  `beq_` ones, `msb_signExtend` for `test`, and immediates that fit the
  narrow type through `ult_setWidth_ofNat` and its kin), which is where the
  convention gets used; the low bits of a sign-extended value
  (`setWidth_signExtend`) for narrow results; for each of hiss's eight
  fixed-width types, `<`, `≤` and `==` as comparisons of its bits, as
  propositions for an `if` and as booleans for a `bool` result
  (`UInt16.decide_lt`, `Int16.lt_iff_slt`, `UInt32.beq_iff`, ...); and a
  `bool` result as the byte C passes (`toBitVec_toUInt8`).
- `link/`: a Goose program linking the proved files themselves and checking
  them against Goose's own code on a million random inputs each (for
  `grid_cell` and `grid_cell_at`, widths that are not zero; for
  `hash_rounds`, up to 1,023 rounds; for `fnv1a`, slices up to 1,023 bytes
  long of a buffer of random bytes, from any offset, empty every sixteenth
  time, the slice passed to the file as goose passes one to C, a `{ data,
  len }` struct, which System V gives `rdi` and `rsi`; for `xor_into`, `dst`
  a slice of one buffer of random bytes and `src` of another, up to 1,023
  bytes from any offset, `dst` empty every sixteenth time, `src` as long as
  `dst` or up to 7 bytes longer, but shorter every eighth time, where the
  file must reach its panic routine having xored exactly `dst`'s bytes before
  `src`'s end, as Goose's own code does before its bounds check fails: Goose's
  own code runs on a copy of `dst`'s buffer, on those bytes, and the two
  buffers must stay the same, around `dst` after each call and whole at the
  end, and `src`'s buffer as it was; `proved/panic.c`'s `xor_into_try` runs
  the file and sees the panic routine reached, which returns to it by a long
  jump while it runs, so that a million calls fit in one process, and is
  goose-goose's C's routine otherwise):
  `goose build -o t main.goose` in `link/`, on Linux x86-64, with goose-asm
  on PATH and CMake installed. The package `proved`'s sidecar names a CMake target, whose
  `CMakeLists.txt` assembles `../../text/add3.asm` and every file each
  `../../text/<name>/MANIFEST` lists as ELF with CMake's NASM support:
  goose-asm from PATH, or the assembler the environment variable `ASM_NASM`
  names when the package is first configured. The assembler reads a
  `.note.GNU-stack` section
  before each file (`--before`), so the program's stack is not executable
  and the files stay as the proofs read them. Since B2.5 goose-goose names
  each function after its name and specialization (`gg_clamp_i16_1`,
  `gg_grid_cell_at_2`, `gg_quarter_round_2`), distinct across the files, so
  each file is assembled as it is, its names its own: `proved/proved.goose`
  declares the symbols themselves, and every call of a panic routine reaches
  `proved/panic.c`'s `gg_asm_division_by_zero` or
  `gg_asm_index_out_of_bounds`, defined as goose-goose's C defines them
  (until B2.5 each file held `gg_function_1`, and nasm's `--prefix <name>_`
  told them apart). The linker keeps only the archive members a program
  calls, and the byte check wants every file of a MANIFEST in the program, so
  `main.goose` calls `text/chacha20`'s B1 steps too, which no theorem is
  about, on a million random inputs against Goose's own. `chacha_block`,
  ChaCha20's block function as B2.5 ships it, on RFC 8439's block of section
  2.3.2 and on a million random states and outs, against Goose's own code;
  the state must come back as it was. For
  `quarter_round`, a million random states, each index below 16 fifteen
  times in sixteen (so two of them are often equal), else -1, 16, 17 to
  1040 or any `i64`: with every index in bounds, the file and Goose's own
  quarter round, on a copy, must leave the same 16 words; with one out of
  bounds, the file must reach its panic routine and leave the state as it
  was, as Goose's own code does, whose bounds checks all come before its
  first store (`panic.c`'s `quarter_round_try` catches the routine in the
  process, as `xor_into_try` does). `link/panic.sh PROGRAM` runs the
  program with `divide-by-zero grid_cell` and `divide-by-zero grid_cell_at`,
  the panic of the inlined division, and each must end as goose-goose's C
  ends on a zero divisor: nothing on stdout, `goose runtime error: division
  by zero` on stderr, exit status 1; and with `index-out-of-bounds xor_into`,
  `xor_into.asm` on a `src` shorter than its `dst`, and
  `index-out-of-bounds quarter_round`, `quarter_round.asm` with an index of
  16, each called straight, which must end as the C ends on an index out of
  bounds, `goose runtime error: array index out of bounds`, exit status 1. A call of a function outside
  its file is nasm's `call f`, an `R_X86_64_PC32` relocation, which an
  executable takes (as
  `goose build` and goose-goose link the files) but a shared object
  refuses against a symbol another object could take over; `goose run`'s
  JIT library is one, so the package links its calls to its own
  definitions there (`-Bsymbolic`, for shared libraries only).

  `link/bytecheck.sh [--corrupt] PROGRAM...` runs Graken's byte check,
  `byte_check` from the pinned Graken (`lake build graken/byte_check` here,
  or `BYTE_CHECK=path`), on each program that links the proved files: `t`,
  or the JIT library `goose run` loads. The files are `statements.txt`'s:
  each theorem's `code:` line names the MANIFEST its `asm_text_nasm` line
  reads and that line's SHA-256 pin, which the check requires of the
  MANIFEST, as the MANIFEST's of each file; the files are assembled as they
  are, so their names are the program's symbols. For every file, as the loader maps the program (from
  `PT_LOAD` segments that are not writable, and no `DT_TEXTREL`): its first
  label's symbol is in `.text`, exactly once; from there each instruction
  line's bytes, decoded by Doppio's decoder, are the instruction Graken's
  reader gives for the line, each label where the decoding reaches it; each
  `extern` name is its symbol, and the call or jump that names it lands
  exactly there (a panic routine, `gg_asm_division_by_zero` or
  `gg_asm_index_out_of_bounds`, which is what an `ends`'s `label!
  "gg_asm_division_by_zero"` or `label! "gg_asm_index_out_of_bounds"` stands
  for);
  a table would be checked byte for byte where its first use reaches. Any
  failure names the file's line and why. With `--corrupt`, `link/corrupt.py`
  then patches copies of each program, finding the bytes with its own
  reading of the ELF file, in eight places: `qr_step.asm`'s `rol eax, 16`
  made a rotation by 17, `grid_cell.asm`'s call of the panic routine pointed
  at `grid_cell_at`'s entry, `hash_rounds.asm`'s `jne .L6`, the back edge
  of its turns of eight, one byte short, `fnv1a.asm`'s `movzx r9d, byte
  [rdi+rdx]` made to read `[rdi+rdx*2]` (its SIB byte's scale),
  `xor_into.asm`'s store `xor [rdi+r8], r9b` made `or`
  (its opcode), its bounds check's `jae .Lbounds` made `jb`,
  `quarter_round.asm`'s last bounds check `cmp r8, 16` made to compare with
  17, and its store `mov [rdi+rsi*4], r9d` made to write `[rdi+rsi*8]`; the
  check must fail on each, at that line (`qr_step.asm:10`,
  `grid_cell.asm:34`, `hash_rounds.asm:30`, `fnv1a.asm:12`,
  `xor_into.asm:14`, `xor_into.asm:12`, `quarter_round.asm:13`,
  `quarter_round.asm:36`). CI's link job runs both on `t`;
  the link test on a Linux machine runs them on the programs and JIT
  libraries of clang 17 and GCC 14.1, with nasm and with goose-asm.

Every theorem rests on Lean's standard axioms alone (propext,
Classical.choice, Quot.sound); CI checks that.

`./recheck.sh` re-checks every theorem `statements.txt` lists (the twelve),
with everything they depend on (9,761 declarations), in checkers
independent of Lean's own kernel:
con-leche and con-ron, which ship with the toolchain (con-leche with a Lean
proof that it never accepts a proof of False), and on x86-64 Linux Doppio,
whose own machine code is proved: its binary is fetched at a pinned commit
and refused unless its SHA-256 is the one theorem `Doppio.sound` names. The
script also checks that the export holds every theorem, since `leanexport`
exits 0 for a name it doesn't know. CI runs it after `lake build`.
`./recheck.sh --doppio export.ndjson` runs Doppio alone on an export written
elsewhere, on an x86-64 Linux machine that needs no Lean.

`statements.txt` pins what every theorem claims, so that a weakened
contract or an added assumption cannot go in unnoticed: a proof checks
only what its statement says. A review of NoCompiler, another checker of
assembly, found two theorems it accepted about programs that are not
equivalent, and both gaps were in the statements: a precondition inferred
and added, and callee-saved registers not observed.

`./statements.sh` builds, then runs `Statements.lean`, which finds every
`*_meets_code` theorem of GooseAsm's modules and writes, for each:

- its type, printed with fixed options (full names, the types of binders,
  no proofs);
- its code: the program `asm_text_nasm` read, printed, the MANIFEST it was
  read from with that file's SHA-256, and the SHA-256 of each file the
  MANIFEST lists, all checked against the files, and the functions the
  files call outside them; the entry label and the stack reservation; and
  each callee whose code the theorem places beside its own;
- its contract: the ghost structure, and every field, the defaults
  included (`ends`, `acc`);
- its specification: the function of hiss's translation that `res`
  names, with the translation's first line, SHA-256 and body, and the
  SHA-256 of the Goose source and the source's line that declares the
  function (which says which of its slices it may write);
- any other definition of GooseAsm its type depends on, in full.

Once for all of them it writes the convention they are stated in, in
full: X86WP's `Contract.Meets` and what it is made of, `Contract.Outcome`,
System V's `Call`, `Ret` and `SavedRegs`, the stack (`StackOK`, `RetCell`,
`Reserve`, `Owned`), the placement (`XInfixAt`), and the memory: the
separation logic `pre`, `post` and the caller's frame are stated in
(`SepProp`, `Satisfies` and `KMatches`, which tie it to Kraken's memory,
`sepConj`, `Disjoint`, `CellDisjoint`, `union`, `emp`, `anyHeap`), the
read-only bytes a slice's `pre` names (`pointsToBytesRO` by its
equations, `pointsTo8RO`, `singletonRO`), and the read-write bytes of a
slice the function writes (`pointsToBytes` by its equations, `pointsTo8`,
`singleton`), with the `∃∗` and the `⌜⌝` of its `post` (`sepExists`,
`pure`). The callee-saved
registers are observed there, not in the contracts: with `r15` dropped
from `SavedRegs` in a copy of Graken (X86WP's call rule, `afterCall_eq`,
needs it, and was admitted with `sorry` for the test), the five theorems
of B1 and B2.1, which make no call, still built on the standard axioms
alone, and this section was the only thing that changed; `grid_cell_at`,
which called until B2.4 inlined its callee, went through that call rule.
No theorem calls now, so this section is where a change of `SavedRegs`
shows. Then come the panic routines an
`ends` may name, and `Hiss.Res`. The rest of the semantics, Kraken's instructions,
is pinned by Graken's revision; the file names the toolchain and the
revisions of Graken and hiss, so a bump changes it.

The run fails, after writing the file, if:

- a module under `GooseAsm/` is not imported by `GooseAsm.lean`, or a
  theorem concludes `Contract.Meets` but is not named `*_meets_code`: it
  would escape the audit;
- a theorem rests on an axiom beyond the standard three;
- a theorem is not `∀ [XHost] {k : Nat}, XInfixAt code k → Contract.Meets
  C d (label! "f")`: the placement its only hypothesis, `code` read by
  `asm_text_nasm`, `C` and its ghost structure of the theorem's module, `d`
  a numeral below 2^32 (from 2^64 up every contract is met,
  `Contract.Meets.of_large`), and the entry a function label of the code;
  but for a callee's placement: one more `Nat` and `XInfixAt Callee.code
  k'` for each, after the theorem's own (`{k k' : Nat}`, then the two
  placements), each the code of another `*_meets_code` theorem, read by
  the same `asm_text_nasm` as the theorem's code (the same file set), whose
  entry the code calls;
- the MANIFEST or a file it lists is not the one the proof was built from;
- `args` is not one equation per ghost field, in order, with that
  argument's System V register: the whole register for 64 bits, the low
  half for 32, and the low half zero- or sign-extended for 8 and 16 (the
  narrow-args convention), nothing more. A slice of `u8` (goose-goose's
  header writes `[:]1`, hiss's parameter is `Array UInt8`) takes two
  registers, as goose's C passes its `gg_slice { void *data; int64_t len;
  }`, the pointer then the length, and its equation is its length
  register read as that `int64_t`, the number of elements:
  `(regBits len t).toInt = ↑x.data.size`, which also says the length is
  not negative and below 2^63. Its pointer register is `pre`'s and `acc`'s.
  An array of `N` `u32`s by reference (`u32[N]&` in the source, `&<4N>` in
  the header, hiss's parameter `Array UInt32`) takes one register, its
  pointer, as goose's C passes it, and its equation is `x.f.size = N`, the
  length its type gives it: a call passes no length, and Goose's type admits
  no other, where hiss's `Array UInt32` would. Its pointer register is
  `pre`'s and `acc`'s;
- the Goose source's line that goose-goose's first line names (`line N`)
  is not exactly `fn f(p: T, ...)` with the header's parameter types, but
  for a `u8` slice, `[:]1` in the header, which is `const u8[:]`, a slice
  the function may only read, or `u8[:]`, one it may write: goose-goose's
  header writes both alike, and this is the one line of Goose the audit
  reads; and for a reference to an array of `u32`, `&<B>` in the header,
  which is `u32[N]&` with `4N = B`, an array the function may write (`const
  u32[N]&`, another element type or another length fail). A `void` function
  must write slices or arrays, which hiss translates to a `Hiss.Res` of their
  elements after the call, `Array UInt8` or `Array UInt32`, or for several the
  tuple of them in order (`Array UInt32 × Array UInt32`: hiss returns each
  slice or reference a function may write, after its result if it has one); a
  function that writes and returns a value is not a shape the audit knows
  yet, nor a `void` function that writes none;
- `pre` and `post` are not exactly, in order, the bytes of each slice
  argument where its pointer register points, or `acc` not exactly access
  to them, all at the entry state's registers (each slice's or array's, in
  the order of the arguments). A slice the function only
  reads is read-only bytes, the same in both (`rdi ↦ᵣ Slice.bytes
  x.data`), with read access (`RdOK rdi x.data.size`): a theorem assumes
  of it only what its caller's slice holds, gives the same bytes back and
  writes none of them, a read-only cell having no store rule. A slice it
  writes is read-write bytes in `pre` (`rdi ↦ₛ Slice.bytes x.dst`), with
  write access (`WrOK rdi x.dst.size`), and in `post` the elements hiss's
  function gives for it, `∃∗ v, ⌜spec <the fields> = .ok v⌝ ∗ (rdi ↦ₛ
  Slice.bytes v)`: where the call returns, the slice holds what hiss's
  function succeeds with; of a function that writes several, each its own
  piece with its part of hiss's tuple (`v.1`, `v.2`). An array of `N` `u32`s
  by reference is the same as
  a written slice with its words' little-endian bytes, `rdi ↦ₛ Words.bytes
  x.x`, and write access to its `4N` bytes, a numeral (`WrOK rdi 64` for
  `u32[16]&`). A read-write cell is exclusive and read-only cells are not
  (`CellDisjoint`), so a written slice's or array's `pre` keeps its bytes
  apart from every other argument's and from the caller's frame: the
  contract covers the calls where it overlaps no other argument, which
  hiss's translation, each a value, needs. With no slice or array, `pre`,
  `post` and `acc` are `emp`, `emp` and `True`. A piece more
  (`⌜x.data.size < 100⌝`, or a writable byte at the slice's address, which
  no heap holds beside the read-only one: a `pre` no caller meets), fewer
  bytes, another register or array, the slices in another order, read-only
  bytes for a written slice or read-write ones for a read slice, `post` at
  the return state's register, `emp`, unchanged or any bytes for a written
  slice, a longer `acc`, write access to a read slice or only read access
  to a written one: all fail;
- `pre`, `args` or `acc` reads the entry state other than through the
  argument registers and `rsp`, so never `rax`, or names the
  specification: none may assume the result;
- a conjunct of `acc` or a `∗`-piece of `pre` reads no entry state
  (`x.a ≠ 0`, `⌜x.a ≠ 0⌝`): a precondition on the arguments alone would
  narrow the inputs covered, outside `args`, so an access fact or a
  points-to is stated through the registers (`RdOK t.regs.rdi.toBitVec n`);
- `res` does not say that the low w bits of `rax` are hiss's function,
  named, of the ghost's fields in order, w at least the result type's
  width and the value zero- or sign-extended above it; the function is
  the one goose-goose's first line of the `.asm` names, with the signature
  that line gives, in the translation whose first line names the same
  Goose source, which imports Hiss alone. The file is named after the
  function, and the source is its directory's, `text/<dir>/<dir>.goose`.
  For a function that can abort, whose translation is a `Hiss.Res` of the
  result type, `res` is `∃ v, <the function of the fields> = .ok v ∧` that
  equation of `v`; for a `void` function, which writes a slice, exactly `∃
  v, <the function of the fields> = .ok v`, that it succeeds, nothing of
  `rax` (the slice's elements are `post`'s);
- `ends` is not `False`, nor, for a function that can abort, exactly the
  panic outcome: its four conjuncts, in order, at a routine of the audit's
  list (`panicRoutines`: `gg_asm_division_by_zero`, for
  `Hiss.Abort.divByZero`, and `gg_asm_index_out_of_bounds`, for
  `Hiss.Abort.outOfBounds`, goose-goose's C's routine for an index that is
  not below its length, both printed in `statements.txt`) that a file of
  the code's set calls (`asm_text_nasm_open`'s list). An `ends` outcome need
  not return, nor restore the callee-saved registers: a conjunct dropped,
  another abort or routine, an argument register named, a disjunct, all
  fail. A routine goes on the list by a reviewed change there; one that
  took arguments would add their equations to the outcome's form.

The audit's mutation test, each contract changed and its proofs left with
`sorry`, each caught by its check besides the axiom one (24 of 24): in
`ends`, the abort dropped, another abort, another routine, a disjunct,
`True`, `EntryAligned` or the direction flag changed, the arguments
swapped, an argument register named, the panic on absdiff_u32 (no `Res`),
a listed routine no file calls; in `res` of a `Res`, a plain equation, 16
bits of 32, the success or the equation dropped, another value; of a plain
specification, a value written by hand, 16 bits of 32; beside the
placement, code no theorem is about, another file set's theorem's code,
the own code twice, a hypothesis, the callee's placement first. And for
the slice shape, on `fnv1a`'s contract (18 of 18): in `pre`, the
points-to dropped, read-write bytes, three bytes of them, at the length
register, a fact on the ghost beside it, a writable byte at the same
address beside it; in `post`, `emp`, read-write bytes, the return state's
`rdi`; in `acc`, dropped, one byte, write access instead, write access
besides; in `args`, the length unsigned (`toNat`), the pointer register,
a bound on the size besides; in `res`, a value written by hand; in the
ghost, a pointer field beside the bytes (run again on the audit that knows
a written slice: 18 of 18). And for a slice the function writes, beside
one it reads, on `xor_into`'s contract (26 of 26): in `pre`, `dst`
read-only, `src` read-write, the two swapped, `dst`'s bytes dropped, a fact
on the ghost beside them (`⌜dst.size ≤ src.size⌝`, which would leave out the
panic), `dst` at its length register, `src`'s elements at `dst`'s place; in
`post`, `dst` given back unchanged, any bytes for `dst` (no link to hiss),
`dst` at the return state's `rdi`, `src` given back read-write, `dst`
read-only, hiss's function of the slices swapped; in `acc`, `dst` readable
only, `src` writable, `src`'s access dropped, `dst` writable a byte
further; in `args`, the length registers swapped, `dst`'s length unsigned;
in `res`, `True`, an `rax` equation besides, hiss's function of the slices
swapped; in `ends`, the division routine (which no file calls), another
abort; in the source, `dst` declared `const`, `src` declared writable. And
for an array by reference, on `quarter_round`'s contract (32 of 32): in
`pre`, read-only bytes, fifteen words of the sixteen, at an index register,
a fact on the ghost beside it (`⌜x.size = 16⌝`), dropped, another encoding
(a byte for each word), a writable byte past the array beside it; in
`post`, `emp`, the state given back unchanged, any bytes (no link to hiss),
the return state's `rdi`, read-only bytes, hiss's function with two indices
swapped; in `acc`, dropped, read access only, 60 bytes, 4 more bytes
besides; in `args`, the length dropped, 15, at most 16, two index registers
swapped, an index's low half only, a bound on an index besides; in `res`,
`True`, an `rax` equation besides, two indices swapped; in `ends`, the
division routine, another abort; in the ghost, a pointer field beside the
state; in the source, the state declared `const u32[16]&`, `u32[15]&`, or
`u32[16]` by value. `fnv1a`'s 18 and `xor_into`'s 26, run again on the audit
that knows arrays: 44 of 44. And for two arrays a function writes, on
`chacha_block`'s contract (17 of 17): in `post`, one `∃∗` for both, the two
parts swapped, out given the state's part, the state given back as it came
(not hiss's part), out's piece dropped, hiss's function of the arrays
swapped; in `pre`, the state read-only, the two swapped, out at the state's
register; in `acc`, the state's access dropped, the state readable only; in
`args`, out's length dropped, 15; in `res`, `True`, the arrays swapped; in the
source, the state declared `const u32[16]&`, out `u32[8]&`. The earlier 76,
run again on this audit: 76 of 76.

`add3` is hand-written: it has no Goose source, so no specification, and
its `res` is written by hand. It is on the audit's list of hand-written
routines (`handWritten` in `Statements.lean`), and a theorem with no Goose
source that is not on the list fails.

The checks leave to the reviewer of the diff: the program (code emitted
afresh has another MANIFEST hash, and its instructions are printed); the
content of a specification, shown by its body and hash; the slice
convention (that goose passes a slice as `{ data, len }` in two
registers, that hiss's `Array UInt8` is the elements, `Slice.bytes`'s
order, and that hiss returns a written slice's elements after the call;
the source's line says `u8[:]` or `const u8[:]`, which the audit checks);
that a written slice overlaps no other argument, the meaning of hiss's
translation and what Goose's `distinct` would promise, which the source
cannot say yet (`xor_into`'s aliasing note, above); the narrow-args
convention itself, an explicit assumption; the stack
reservation, bounded but not fixed; add3's `res`; the convention, on a
Graken bump; and the list of panic routines, with what each stands for
(that a routine prints the C's message and never returns is the C
runtime's, which the link test checks, not a proof).

CI runs `./statements.sh --check` after `lake build`: it writes the
statements again and fails on any difference from the committed file, or
on a failed check. The axiom step and `recheck.sh` take the theorems
`statements.txt` lists (`./statements.sh --list`, which needs no Lean), so
a new proof is checked by all three.

When a statement changes on purpose (a new routine, a contract that reads
memory, a Graken or hiss bump), run `./statements.sh`, review `git diff
statements.txt`, in which every changed line of a type, a contract or the
convention is a change of what is proved, and commit it with the change
that made it. A kind of contract the checks do not know yet (a slice of
wider elements, an array of another element type or one the function may
only read, a function that writes a slice and returns a value or writes
two, a pointer to a struct, a vector argument, a result in memory)
fails a check by design: extend the check in `Statements.lean` in the same
change, so that it is reviewed with it, as the `u8` slice was with
`fnv1a`, the written one with `xor_into`, and the array of `u32` by
reference with `quarter_round`.

`text/regen.sh path/to/goose-goose.git@REF path/to/hiss` regenerates each
`text/<name>/` and its `GooseAsm/Spec/<Name>.lean` from the `<name>.goose`
beside it, with a goose-goose built from commit REF (or from a checkout's
working tree, without `@REF`), and lists what changed. goose-goose writes
a file for each function it takes (`-o out.c -s dir <name>.goose` names
them `gg_<function>_<id>.asm` since B2.5); regen.sh names each after its
function, as the file's first line names it, and MANIFEST lists them all.
The files are each function as goose-goose takes it on its own
(`--leaves`): B2.4's callers rule keeps in C a function that a caller
staying in C would inline; `--leaves` lifts that rule alone, as
goose-goose's `make bench` times each function. Since B2.5 a source's
`main` moves too, its prints islands of C, so that the rule lets its
functions go with it, and each source writes `gg_main_0.asm` beside them
(with `--leaves`, or with `--all` for the rest): `main` is no function a
proof is about, and regen.sh leaves out the file whose first line names it.
A source with the line `// regen.sh: --all` takes what `--all` adds too,
and each file `--leaves` writes must come out the same with `--all`. Each file is
written with `--lines`: `%line N+0 asm/text/<name>/<name>.goose` before
each run of instructions from line N of the source, the source named from
the repository's root (`--line-prefix`), so that goose-asm's `-g` line
tables point into the Goose source and no file carries a local path.
Graken's reader takes such a line as an empty one, nasm and goose-asm
assemble the same bytes with it as without, and regen.sh checks that each
`%line` names the file's own source so. Every file is goose-goose
0049329's (B2.6: a loop's 64-bit constants in registers across it, short
counted loops unrolled and their copies folded; against B2.5's 24fd64d,
`fnv1a.asm`'s prime moved before its loop and `hash_rounds.asm` became
two loops, and every other file is the same byte for byte; B2.5 named the
symbols after their Goose functions, `gg_<name>_<id>`), and every spec is
hiss 0.7.0+dev's (the
fork's dev, ce5a3c7; hiss 0.7.3, upstream's release with our merged
fixes, translates every source the same but for its version line, so the
pin stays). Code emitted afresh for the same source changes the MANIFEST's
SHA-256 in the proof's `asm_text_nasm` line and in `statements.txt` and, if
it computes the result another way, the rewrites of the result step; a
translation emitted afresh changes its SHA-256 in `statements.txt`.

## A loop proof, as a template

What `hash_rounds_meets_code` needed, for the loops after it, and what it
added when B2.6 unrolled its loop into two; what `fnv1a_meets_code` added
for a loop over memory, what `xor_into_meets_code` added for a loop that
writes memory and can panic, what `quarter_round_meets_code` added for an
array by reference with a bounds check per index, and what
`chacha_block_meets_code` added for a loop with a stack frame and a long
body (the last five parts).

**Which loops can be proved.** A specification is hiss's translation, and
hiss 0.7.0+dev (and 0.7.3, the same) translates:

- `for i in lo..hi` and `for i in n` to Lean's `for` over the legacy range
  `[0 : c]`, `c` the trip count (`hi.toNat - lo.toNat` for 64-bit bounds,
  `Hiss.rangeCount lo hi` of the bounds cast to `Int64` for narrower ones),
  in `Id.run do`, the loop's state a `let mut` and the binding `let i :=
  lo + _h0`, cast to its type. That `for` is `Std.Legacy.Range.forIn'`, a
  structural recursion on a fuel: its equations are there to use. These
  loops can be proved now. A body that can abort (an index, a division)
  puts the `for` in `Res` instead of `Id`: the same `for`, a fold in `Res`
  (the writing part, below).
- `while` to Lean's `while`, `Lean.Loop.forIn`, a `partial` definition, and
  a recursive function (tail calls among them, which goose-goose makes a
  loop) to a `partial def`: the kernel sees neither's body, so nothing can
  be proved about them. hiss's `--bounded-loops` turns a `while i < n { ...;
  i += 1; }` into a `for` over `Hiss.rangeCount i n`; recursion needs hiss to
  emit a terminating definition (a fuel, or `termination_by`) first.
- `for x in s` over a slice to a `for x in s` over its `Array` in `Id.run
  do`, `Array.forIn`, whose equations Lean has: provable, and proved for
  `fnv1a`, with the slice's memory in the contract (the last part).

**The specification as a function of the trip count.** `unfold` the
function, then `simp only [Std.Legacy.Range.forIn_eq_forIn_range',
List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure]` (Lean's lemmas:
the range to `List.range'`, a body that always yields to a fold), then
`Range.foldl_const` where the body never reads its binding (`Nat.repeat
step c init`) or `Range.foldl_range'_succ` where it does, and the range's
size (`List.length_range'`, `Std.Legacy.Range.size`): `hash_rounds_eq`,
`hash_rounds n h = Nat.repeat round n.toNat h`. A body with `break`,
`continue` or `return` does not always yield: take `List.forIn_cons` one
step at a time instead of the fold.

**The code's shape.** B2.4 lays a loop out rotated: the entry tests the
count and jumps past the loop (`test rdx, rdx`, `je .L3`, for
`hash_rounds`' rounds left over), the head `.L4` is the body, and the back
edge tests the flags of the body's last arithmetic (`add rdx, -1`, `jne
.L4`), which X86WP's normaliser gives as `(rdx - 1#64 == 0#64) = false`. A
loop that never reads its binding counts `hi - lo` down to 0 in a 64-bit
register (a narrower count is zero-extended into it first). Since B2.6 a
short one is unrolled into two such loops, one after the other (the part
on an unrolled loop, below).

**The cut table and the invariant.** A constructor of `inductive Cut` for
each loop's head, a cut there for each number of trips done (`Cut.rem (j :
Nat)` for the rounds left over), as Doppio cuts its loops; `lab` gives the
head's label as Graken's reader scopes it, `gg_<function>_<id>.L<k>`. The
invariant at `.rem j`, `pre`, with `N` the count as a number:

- what the entry gave and the code keeps: `rsp = t.rsp`, `SavedRegs t s`,
  `s.df = false`, `Kept t s`, `RdOK rsp 8`;
- the trips' bound, `j < N % 8`: the head is reached only with a trip to
  go;
- the count register as the trips to go, as a number: `rdx.toNat = N % 8 -
  j`, which `bv_omega` relates to `j` and `N`, and which shows that `rdx -
  1` neither wraps nor is 0 but at the last trip;
- each register of the loop's state as hiss's state after `j` trips:
  `rax.toBitVec = (Nat.repeat round j h).toBitVec`. Indexing the cut by
  `j`, a ghost, names that state with no existential;
- each register the loop keeps for the code after it, as the code before
  it left it: `rdi` (`N / 8`, the second loop's count) and the constants in
  `r8` and `r9`.

`mem` is the entry's memory assertion, here with nothing to change (a loop
over memory says there what `j` trips have written); `meas` is the trips
to go and what comes after them, `N % 8 - j + N / 8 + 2`, so that leaving
the loop for the second one's head, or for the return, is a step down too,
and `N + 3` at the entry. The invariant stays in the cut table: the
contract is of the audited shape (arguments in registers, the result
hiss's function), so the statement audit needed no new shape.

**The regions and the tactics.** Each region is `have hk : XInfixAt
blocks.code k := blocks.code_eq ▸ hk` (`asm_blocks`: `xrun` follows a jump
only into a block that starts with its label), `xenter hk`, `obtain` the
cut's facts, `xrun hk`. `xrun` follows the jumps and fall-throughs into
blocks that are not cuts (`.L3`) and stops at a jump into a cut and at
`ret`, one goal for each path, its branch conditions inaccessible
hypotheses (`have h : <the condition> := by assumption` names one, as
`rename_i` does; `simpa using` makes `(a == b) = false` an `a ≠ b`). At a
jump into the head, `xcut (.rem (j + 1))` leaves three goals: the
invariant (the kept facts reused, the count's by `bv_omega`, the state's
by the step lemma), the memory (`exact hm`) and the measure (`omega`). At
the return (a cut of its own, `.done`, since B2.6), `ret`, `xend` and the
contract's return lemma (`rounds_ret`), `xsep` for the memory. The step
lemma is the body as the code computes it, `round_toBitVec`: `(round
r).toBitVec = r.toBitVec <<< 5 - r.toBitVec + 7#64`, by
`BitVec.shiftLeft_eq_mul_twoPow` and `bv_omega`; `bv_omega` is `omega` on
the bits' numbers, on the standard axioms, unlike `bv_decide`.

**No lemma was added to Graken or X86WP.** X86WP's rules step through the
body, the flags of `add` and the back edge, and its cut fixpoint
(`Cuts.runs_label`), `xenter`, `xcut` and `xend` do the rest. The new
lemmas are GooseAsm's: `Range.lean` for hiss's `for`, and the module's own
step and specification lemmas.

**Next shapes.** A 32-bit count: the same invariant, with `Hiss.rangeCount
0 (cast n) = n.toNat` for hiss's count. A loop that reads its binding
(`s += i`, B2.4 counts it up and compares): a second register as `lo + i`
in the invariant, and `foldl_range'_succ`. Nested loops: an inner cut
indexed by both counts, the measure lexicographic (`X86WP.Loop.lex`). A
loop over a slice: below.

### A loop unrolled

What `hash_rounds_meets_code` added when B2.6 unrolled its loop eight
times: two loops in one function, registers that a loop reads and never
writes, and the unrolled copies' composition.

**Two loops, a cut each.** The rounds left over and the turns of eight are
two loops, one after the other, each head a cut indexed by its own trips
(`.rem j` at `.L4`, `.unr q` at `.L6`), and the return a cut too (`.done`
at `.L1`, measure 0). Every path from a cut reaches a cut further on: the
first loop's measure is its trips to go plus the second's count and 2, the
second's its trips to go plus 1. The second loop's invariant counts the
rounds done in both, `rax` the round repeated `8 * q + N % 8` times, so
that it is entered at `q = 0` from the first loop's last trip (`j + 1 = N
% 8`) and from the entry (`N % 8 = 0`) alike.

**The count's split.** `and rdx, 7` and `shr rdi, 3` split the count:
`and7` and `shr3` make the registers `N % 8` and `N / 8` as numbers
(`BitVec.toNat_and` with `Nat.and_two_pow_sub_one_eq_mod`,
`BitVec.toNat_ushiftRight` with `Nat.shiftRight_eq_div_pow`), so that
`omega` reasons with them, and `Nat.mod_add_div` ties them to `N`. One of
`xrun`'s paths cannot run (no round left over and no turn, after the first
test found `n ≠ 0`): `exfalso`, then `omega`.

**Constants in registers.** B2.6 hoists a loop's 64-bit constants, which
no immediate holds, into registers before it, so the invariant of each
loop that reads one states the register's value (`r8.toBitVec =
199007908736#64`): the entry's `mov` puts it there (at `xcut`, `dsimp`
leaves the literal's equation `True`) and no trip writes it, so each
trip's cut passes the fact on. `fnv1a`'s prime in `r8` is the same.

**The composition lemma.** A turn computes `r8 + rax * r9`, X86WP's normal
form of `imul rax, r9` and `add rax, r8` (`add` writes source plus
destination). `round8` makes eight rounds one product and one sum in
`UInt64`, `Nat.repeat round 8 r = r * 852891037441 + 199007908736`, by
`simp only [Nat.repeat, round, UInt64.add_mul, UInt64.mul_assoc,
UInt64.add_assoc]`, whose simprocs fold the numerals, and `rfl`;
`round8_toBitVec` states it as the code computes it. `Range.repeat_add`,
`Nat.repeat f (m + n) b = Nat.repeat f m (Nat.repeat f n b)`, makes a turn
eight rounds more (`rounds_turn`), and `Nat.div_add_mod` the last turn's
count `N` (`rounds_all`). The turn's new `rax` is rewritten to its spec
form before `xcut`, as `fnv1a`'s product is (the memory part, below).

**No lemma was added to Graken or X86WP.** The new lemmas are GooseAsm's:
`Range.repeat_add`, and the module's composition, split and count lemmas.
The module builds in 3 seconds.

### A loop over memory

What `fnv1a_meets_code` added, for loops that read a slice.

**The specification as a fold over the prefix.** hiss's `for b in data`
over the `Array` is `Array.forIn`; `unfold` the function, then `simp only
[Array.forIn_pure_yield_eq_foldl, Array.foldl_toList, Id.run_pure,
Id.run_bind]` and `rfl` against the step as hiss writes it give
`fnv1a_eq`, the fold of `step` over `data.toList`. The state after `i`
trips is the fold over `data.toList.take i` (`prefixHash`): no trip is the
initial value (`prefixHash_zero`), one trip more is `step` of the next
element (`prefixHash_succ`, by `List.take_succ_eq_append_getElem` and
`List.foldl_append`), and `i = data.size` is hiss's value
(`prefixHash_size`, `List.take_length`). The step lemma is the body as the
code computes it, here `(step h b).toBitVec = (h.toBitVec ^^^
b.toBitVec.setWidth 64) * 1099511628211#64` (`simp` with hiss's
`cast_u8_u64_eq`).

**The contract.** The ghost is hiss's parameters, the slice an `Array
UInt8`; the slice is two registers, the pointer then the length. `args`
is the length register read as goose's `int64_t`: `rsi.toBitVec.toInt =
data.size`, which bounds the size below 2^63, so the code's signed tests
(`jle` on the length, `jl` at the back edge) are the spec's count; `toNat`
would not do, a length from 2^63 up being negative to the code. `pre`
and `post` are `rdi ↦ᵣ Slice.bytes data`, read-only bytes, the same in
both, `acc` is `RdOK rdi data.size`, and the reservation 0: the code reads
the slice and writes nothing. The audit checks exactly this shape.

**The invariant's memory.** The cuts after the entry state the slice's
bytes at the cut's own `rdi` (`s.regs.rdi.toBitVec ↦ᵣ Slice.bytes
data`), with `s.regs.rdi = t.regs.rdi` among the facts: the address the
code computes is `s.rdi + s.rdx`, so the read's offset normalises to
`rdx`. At the entry's `xcut`, the entry's `pre` (at `t.regs.rdi`) is
turned into it by `hdi`; at the return, back. The other facts are the
template's, with `rdx.toNat = i`, `rsi.toInt = data.size`, the prime in
`r8` (which B2.6 loads before the loop: the part on an unrolled loop's
constants, above) and `RdOK rdi data.size` (for the read's access) kept.

**The read.** `movzx r9d, byte [rdi+rdx]` is stepped by `xrun` itself once
the module imports `X86WP.Rules.Window`, whose `@[xside]` lemma
`MemRd.of_bytesRO_in` reads a load at any offset of read-only bytes (and
`MemRd.of_bytes_in` of read-write ones): it picks `rdi ↦ᵣ bytes` out of the
memory, solves the offset `(rdi + rdx - rdi).toNat` to `rdx.toNat`, and
asks `rdx.toNat + 1 ≤ bytes.length` of `omega`, which needs `hlen :
(Slice.bytes data).length = data.size` in the context (put there before
`xrun`); the access `RdOK (rdi + rdx) 1` comes from `RdOK rdi data.size`
in the context (`RdOK.within`). The value is `wordOfBytes .W8` of the one
byte at that offset, element `i` by `byte_at` (`List.drop_eq_getElem_cons`,
`bytesW_W8`, `wordOfBytes_bytesW`), zero-extended twice
(`BitVec.setWidth_setWidth`).

**The conditions.** `test rsi, rsi` and `jle` give `(rsi.msb || rsi == 0)`,
which `jle_taken` makes `data.size = 0`; `cmp rdx, rsi` and `jl` after
`add rdx, 1` give `(rdx + 1).slt rsi`, which `jl_taken` makes `i + 1 <
data.size`: both from `len_toNat`, the length register as a number below
2^63 (`BitVec.toInt_eq_toNat_cond`), with `BitVec.slt_iff_toInt_lt` and
`BitVec.toInt_eq_toNat_of_lt`.

**Two cares of the kernel.** The elaborator takes a second over the loop
region; Lean's kernel, checking it, took minutes and gigabytes, in two
places (`debug.skipKernelTC` tells the two apart):

- `xcut`, whose `dsimp` restates the cut's facts of the state after a trip,
  a record whose `rax` holds `(h ^ b) * 1099511628211#64` (`(h ^ b) * r8`
  since B2.6 keeps the prime in `r8`), as facts of its fields. The kernel
  most likely unfolds the product's arithmetic where it compares the
  record with the cut's state, before it reduces the projections. So
  rewrite the new register's value to its spec form before `xcut` (`rw
  [hstep]`, `hstep : <the product> = (prefixHash data (i + 1)).toBitVec`,
  from the step lemma): the kernel then meets `prefixHash`, which does not
  unfold, and the check takes no time. `hash_rounds`'s `<<<
  5`, `-` and `+ 7` met no such cost; its turn of eight, a product too, is
  rewritten the same way.
- A `ret` stepped straight after the trip (`xrun` following the fall-through
  into `.L3`), on the same record: cut the return too (`Cut.done` at `.L3`,
  measure 0), so that `ret` runs on the cut's own state, and the trip's
  last fall-through is an `xcut .done`.

**No lemma was added to Graken or X86WP.** The pinned Graken (741adb5)
reads the load and decodes its bytes (`44 0f b6 0c 17`); the new lemmas
are GooseAsm's: `Slice.lean`, and the module's own specification, step,
read and condition lemmas.

### A loop that writes memory

What `xor_into_meets_code` added, for loops that store into a slice and
whose bounds check can panic.

**The specification as a fold that can fail.** hiss's `for` over a range
whose body can abort (`←` of `Hiss.get`, `Hiss.set`) is in `Res`, and does
not make a plain fold. Show that the body, as Lean elaborates hiss's `do`
block, is `ForInStep.yield <$>` of a step (`trip`: `simp only [trip,
map_bind]` and `rfl`); then `Std.Legacy.Range.forIn_eq_forIn_range'` and
`List.forIn_yield_eq_foldlM` make the loop a `List.foldlM` of the step in
`Res` (`xor_into_eq`). The state after `i` trips is a plain function, by
recursion on `i` (`done dst src i`, `Array.setIfInBounds` of byte `i`
xored), and one trip is `Hiss.get`, `Hiss.get`, `Hiss.set` at hiss's index
`0 + Int64.ofNat j`, which is `j` below `2 ^ 63` (`idx_toInt`): with
`Hiss.get_of_bounds` and `Hiss.set_of_bounds`, a trip within both slices is
`.ok (done (i + 1))` (`trip_ok`), and the one at `src`'s end is `.error
.outOfBounds` (`trip_err`). The fold over the first `k` trips is `.ok (done
k)` by induction (`foldlM_ok`, `List.range'_concat`, `List.foldlM_append`);
splitting the range at `src.size` gives the abort, the error passing
through the rest of the fold (`xor_into_short`); and `Hiss.rangeCount 0
(Hiss.len a)` is the size, below `2 ^ 63` (`rangeCount_len`). So hiss's
value is `done dst src dst.size` where `src` is as long as `dst` at least
(`xor_into_ok`), and `.outOfBounds` where it is shorter.

**The contract.** A slice the function writes is read-write bytes in
`pre`, `rdi ↦ₛ Slice.bytes dst`, with write access in `acc`, `WrOK rdi
dst.size` (read access comes with it, `RdOK.within_wr`); in `post`, at the
entry's register, the elements hiss's function succeeds with, `∃∗ v,
⌜xor_into dst src = .ok v⌝ ∗ (rdi ↦ₛ Slice.bytes v)`; `res` is the success,
`∃ v, xor_into dst src = .ok v`. A slice it only reads is as `fnv1a`'s; two
slices take four registers, in order. The panic outcome is `grid_cell`'s,
at `gg_asm_index_out_of_bounds` for `.outOfBounds`, the reservation 16.
The audit checks exactly this shape, reading which slice is written from
the Goose source's line.

**The invariant's memory.** The cuts after the entry state `dst` after `i`
trips at the cut's own `rdi` and `src` at its `rdx`, `(s.rdi ↦ₛ
Slice.bytes (done dst src i)) ∗ (s.rdx ↦ᵣ Slice.bytes src)`, with `s.rdi =
t.rdi` and `s.rdx = t.rdx` among the facts, and the trips' bounds `i <
dst.size` and `i ≤ src.size` (every trip so far passed its check). The
stack's alignment and its 16 bytes' write access, for the panic path's
call, are kept in every cut. The return's cut holds `done dst src
dst.size` and `dst.size ≤ src.size`, which `xor_into_ok` makes hiss's
value; the return's outcome puts it in `post`'s `∃∗`
(`Entails.sepExists_right`, `Entails.pure_right`).

**The check before the load.** `xrun` steps `cmp r8, rcx` and `jae`, and
stops at the load of `src[i]`: its side condition `i + 1 ≤ src.size` comes
from the check just taken, which `xrun` holds only as the branch's
condition, `r8 <u rcx` (the trace, `set_option trace.X86WP.xstep true`,
shows the side goal not closed). Name it (`rename_i`), make it `i <
src.size` (`BitVec.ult_iff_lt`, `BitVec.lt_def`, the length register as a
number), and `xrun` again: `MemRd.of_bytesRO_in` picks `src`'s bytes out of
the two, the offset solved to `r8`.

**The store.** `xor [rdi+r8], r9b` is X86WP's `wpS_xor` on a memory
destination: `MemRd.of_bytes_in` reads `dst`'s byte at offset `r8` of the
read-write bytes, `MemWr.of_bytes_in` writes the result back (both
`@[xside]` lemmas of `X86WP.Rules.Window`), the accesses from `WrOK rdi
dst.size` (`RdOK.within_wr`, `WrOK.within`). After it the memory is `rdi ↦ₛ
replaceWindow bytes i 1 (bytesW .W8 (b ^^^ s))` moved to the front of the
rest: `bytes_trip` (`byte_at`, and `bytes_set`, a one-byte
`replaceWindow` as `Array.setIfInBounds`) makes it `Slice.bytes (done dst
src (i + 1))`. Rewrite it into the state before `xcut`, as `fnv1a` rewrites
`rax`, and `xsep hm` puts the pieces back in the cut's order.

**The panic.** Where the check fails, `i = src.size < dst.size`: `xrun`
follows `jae` into `.Lbounds` and steps `sub rsp, 8`; the `call` is
`grid_cell`'s exit (`wpS_call_endH`, the 16 bytes split by `region16`, the
frame's other pieces absorbed into `anyHeap`), and hiss's function is
`.outOfBounds` (`xor_into_short`).

**No lemma was added to Graken or X86WP**, and the kernel took no time: the
module builds in seconds. The new lemmas are GooseAsm's: the module's
specification, byte, store and condition lemmas.

**Next shapes.** A function that writes a slice and returns a value, or
writes two: hiss returns a tuple, the result first and then each written
slice, so `post`'s `∃∗` would take the tuple's parts and `res` its first;
the audit refuses both until such a proof extends it. A slice of wider
elements: `Slice.bytes` of their little-endian bytes, stores of `w.bytes`
bytes. Calls on overlapping slices are outside both hiss's translation
and the contract: `distinct` in the source, once goose, hiss and
goose-goose take it, would make the separation a promise every Goose call
keeps, and a theorem about such calls would need a specification that
reads memory as the loop goes.

### An array by reference

What `quarter_round_meets_code` added, for code that reads and writes an
array of fixed size through a reference, with a bounds check per index.
No loop: the template's cut table is the entry alone.

**The contract.** hiss translates `u32[16]&` to an `Array UInt32`, which
drops the length, and returns it as the function may write it; goose's C
passes a pointer to its 64 bytes. So the ghost's field is the `Array`,
`args` gives it the length its type gives it (`x.size = 16`: static, in no
register, and the one Goose's type admits), `pre` is its words'
little-endian bytes read-write at the pointer (`Words.bytes`), `acc` write
access to `4 * 16` bytes, and `post` the written slice's `∃∗` over hiss's
value. The audit checks exactly this shape, reading `u32[16]&` from the
source's line and `&64` from the header.

**The specification.** hiss writes `let mut x := x` as `have x := x`, which
hides the `Hiss.get`s from `rw`: `dsimp only` first (zeta), then
`Hiss.get_of_bounds` and `Hiss.set_of_bounds` (the sizes after each `set`
by `Array.size_set`) and `Hiss.bind_ok`, and `getElem!_pos` to state the
result with `x[i]!` (`after`, the four `setIfInBounds`), which keeps
proofs out of the terms (`quarter_round_ok`). The abort is one lemma for all
four checks: `by_cases` on each index in turn, `Hiss.get` failing at the
first out of bounds (`quarter_round_err`).

**The checks and the loads.** `xrun` steps the four `cmp` and `jae` (each
`jae` a goal at `.Lbounds`'s `call`, four panic goals) and stops at the
first load: the side condition `off + 4 ≤ 64` needs the index's bound,
which `xrun` holds only as the branch's condition, `rsi <u 16#64` (the
trace shows the side goal not closed). Name the four (`rename_i`), make
them bounds on the registers as numbers (`BitVec.ult_iff_lt`,
`BitVec.lt_def`), and `xrun` again: X86WP's access and window side goals,
`(rsi.toNat * 4) % 2^64 + 4 ≤ 64` among them, close by `omega` with the
bounds in the context, and it steps the loads, the quarter round, the
stores and the `ret` in one go. The address is `rdi + rsi * 4#64`, the
offset in the state's bytes `(rsi * 4#64).toNat`, which `off4` makes `4 *`
hiss's index (`idx_iff`: an `Int64` not negative and below `n ≤ 2^63` is
its bits as a number below `n`).

**The stores.** After the `ret` the memory is the state's bytes under four
`replaceWindow`s, each of `bytesW .W32` of a stored word, a 32-bit
expression of the four loaded `wordOfBytes`. Rewrite the offsets (`off4`)
and the loads (`Words.word_at`: element `i`, as `x[i]!`), then one lemma for
the four stores, `bytes_qr`, whose four word equations are hypotheses on
its implicit words: `rw [bytes_qr ...] at hm` unifies the words with the
code's expressions and leaves the four equations as goals, so the code's
expressions are never written out. Each closes by `simp only [qr,
qr_step_rot, ...]` and nothing else: `qr_step_rot` and its kin state hiss's
steps as the code computes them, a 32-bit `rotateLeft`, the operands in the
order X86WP writes the code's `add` (source + destination) and `xor`
(destination ^ source). Normalizing both sides with `BitVec.add_comm`,
`xor_comm` and `or_comm` instead, the rotations expanded into shifts by
`rotateLeft_def`, timed out (`acLt`, at 200000 heartbeats).

**Equal indices.** Nothing in the proof assumes the indices distinct: the
four loads read the original bytes, the four `replaceWindow`s and the four
`setIfInBounds` happen in the same order, and `Words.bytes_set` holds at
any index in bounds.

**No lemma was added to Graken or X86WP.** The module builds in 5 seconds.
The new lemmas are GooseAsm's: `Words.lean` (the encoding, `word_at`,
`bytes_set`) and the module's specification, offset and step lemmas.

**The link test.** The linker keeps only the members of the `proved`
archive that the program calls, and the byte check wants every file of a
MANIFEST in the program: a source whose MANIFEST holds files no theorem is
about (`text/chacha20`'s steps and `chacha_block`) has `main.goose` call
each of them too, against Goose's own code, or the check fails with `no
symbol`.

### A loop with a stack frame and a long body

What `chacha_block_meets_code` added: a function that saves callee-saved
registers, keeps values in stack slots, and runs a body of a hundred
instructions per trip.

**The specification.** Each of hiss's loops is the template's fold in `Res`:
the double round's body is eight `quarter_round`s bound in `Res` (`dround`),
`.ok (dr x)` on sixteen words by `QuarterRound.quarter_round_ok` at literal
indices (`qr_lit`); the final loop's trip is a `get`, a `get` and a `set`
(`trip2`), its value `fin` by induction. hiss's literal trip counts are
`OfNat` literals, `Hiss.rangeCount 0 10`, which `rangeCount_lit` makes 10.
Never close `Nat.repeat dr (i + 1) s = dr (Nat.repeat dr i s)` by `rfl`: the
elaborator unfolds `dr` instead, and runs out of heartbeats; `simp only
[Nat.repeat]` rewrites by the equation.

**The frame.** The entry's reservation (104 bytes) is `memRegion (rsp - 104)
104`; `frame13` cuts it into thirteen 8-byte cells, and twelve `bv_omega`
rewrites put their addresses in the form X86WP's normaliser gives the pushes'
and slots' addresses (`rsp - 8`, `rsp - 88`). `xrun` then steps the six
`push`es (each a 64-bit store into its cell), the slot stores, and the 32-bit
store of word 11 into an 8-byte cell (split into the word and a 4-byte
region). The cells after the entry are stated at offsets of the cut's own
`rsp` (`s.rsp + 16 ↦₆₄ 10 - i`, the saved registers at `s.rsp + 56` up), with
`s.rsp = t.rsp - 104` among the facts, as fnv1a states its slice at the cut's
own `rdi`: an address of the entry's `rsp` is not the code's `rsp + 40`, and
`xrun` stops at the first slot access. A slot the body writes with 32 bits
(the spill of word 2) is `memRegion (s.rsp + 40) 8` at the head; at the back
edge, `split8` cuts the target into the two halves, and `xsep` weakens the
written half (`↦₃₂`) to its region. `.done` holds the junk slots as regions
and the saved registers as cells; the region pops them, so `SavedRegs` holds
by projection, and the return cell's read needs `RdOK (s.rsp + 104) 8`, stated
from the entry's `RdOK t.rsp 8`, carried in every cut.

**A long body.** X86WP's `xstep` normalises the whole goal after every step:
over a hundred instructions the registers' terms grow and each step costs
more (a run of the whole body did not finish in 13 minutes). So step a
quarter round at a time (`xstep 13`, the label counting as a step, then `xstep
12`), and make the registers it computed variables (`xgen q1`, `GooseAsm.Gen`):
`q1_rdx` with `hq1_rdx : BitVec.setWidth 64 <value> = q1_rdx`. From each
equation derive at once the small fact the invariant needs, the variable's low
half as hiss's word (`low32`, the input facts, `qr_code`), and clear the
equation. The column round's facts name `qr` of the head's words, the
diagonal round's `qr` of the column round's parts; `dr_words` gives the
sixteen words of `dr` in the same form, so each word goal at the back edge is
`rw [hN, e0]; exact f5a`. A spilled value is re-expressed as the variable's low
half in the goal (`rw [low32 hq3_r8]`) before the next run, so its reload
names the variable. The whole body steps in seconds this way; the back edge's
`xcut` takes no time.

**Stores into an array, many of them.** X86WP's normal form for the length of
a `replaceWindow` (`length_replaceWindow`) repeats the inner list's length, so
sixteen nested stores into `Words.bytes out`, whose length is no numeral,
doubled the term sixteen times (the run took minutes and gigabytes). After each
store, rewrite the bytes into `Words.bytes` of the array with that word set
(`bytes_set_off`, at the literal offset `4 * i`), and give the side solver the
array's length (`attribute [local xnorm] Words.length_bytes
Array.size_setIfInBounds`): every store then meets a list of length `4 *
out.size`. At `.Lret`, `simp only [← add32_mk]` and the double round's words
(`← e0` ...) turn the stored words into `fin`'s.

**Two cares of the unifier.** `Entails.sepExists_right _` left the witness to
unification, which met `fin ... =?= ?v.2` and unfolded `fin` over ten double
rounds: give the witness, and `generalize` `fin ...` into an opaque `F` before
the outcome's entailments (`block_ret`).

**No lemma was added to Graken or X86WP.** The new pieces are GooseAsm's:
`Gen.lean` (`xgen`) and the module's lemmas. Lean's elaborator needs
`maxHeartbeats` 4,000,000 for the loop's region; the module builds in about 50
seconds on an idle machine.

Graken holds Kraken at f354d1e3, where X86WP builds; Kraken's later
byte-based memory model can be brought in when X86WP is ported to it.
