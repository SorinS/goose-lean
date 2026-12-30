# goose-lean/asm

Assembly proofs for goose-goose's code, on Graken (github.com/SorinS/goose-graken,
pinned at 138a55b): Kraken's x86-64 semantics with Doppio's program logic X86WP
and its readers, copied with attribution into a fork of our own, Graken's
own reader of NASM text, which takes goose-goose's `%line` lines since 572d501,
and its byte check of linked programs (A5) since 138a55b. And routines proved
against contracts. Its own Lake project (Lean 4.37.1),
separate from goose-lean's metatheory, which keeps its no-dependency rule.
hiss's Lean library is a dependency, from the dev branch of our fork
(github.com/SorinS/hiss, 0.7.0 with our unmerged fixes, `0.7.0+dev`): the
specifications are that hiss's translations of the Goose sources.

```bash
lake build              # Kraken, X86WP, AsmRead, Graken's NASM reader, hiss, and the proofs in GooseAsm/
```

One Goose source goes two ways, and the assembly between them is read by
each tool that needs it:

1. hiss translates the Goose source to Lean: the specification, in
   `GooseAsm/Spec/`.
2. goose-goose compiles the same source to x86-64 assembly in NASM syntax:
   `text/<name>/<function>.asm`, a file for each function it takes.
3. Graken reads that file when the proof's module builds: `asm_text_nasm`,
   pinned by the MANIFEST's SHA-256. Its NASM reader gives each line's
   instruction, Kraken's own parser must give the same term for the line's
   AT&T spelling, and AsmRead's checker admits only the forms the allowed
   list marks `allowed`.
4. X86WP's rules step through that program in Kraken's semantics, and the
   theorem says it meets a System V contract whose result is the
   specification.
5. nasm assembles the same file, and `link/` checks the program that links
   it against Goose's own code. goose-asm (0.3.1 or later), the assembler
   written in Goose, takes nasm's place through `ASM_NASM`: its objects are
   nasm's byte for byte, and the link test passes the same with it. With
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

nasm encodes every line of the nine files as written: Doppio's decoder, as
the pinned Graken extends it, reads each line's bytes, from nasm 3.02 at its
default optimization and at `-O0`, back as the instruction the reader gives,
and nasm 2.14.02 and goose-asm write the same bytes. A call of a function
outside its file (the panic routine) is `e8` and a placeholder that the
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
    panic path at its own `.Lpanic` (`gg_function_2.Lpanic`).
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
- `GooseAsm/HashRounds.lean`: B2.4's proof pilot, a loop. The source,
  `text/hash_rounds/hash_rounds.goose`, advances `h` by `n` rounds of `h *
  31 + 7` with `for i in 0..n`, a loop whose body never reads its binding;
  goose-goose (`// regen.sh: --all`: its eligibility rule keeps every loop
  in C, which the C compilers close, unroll or vectorize) counts it down to
  0 as B2.4 lays such a loop out, rotated, its test at the bottom and a copy
  before it: `mov rax, rsi`, `test rdi, rdi`, `je .L3`; at `.L1` a round,
  `mov rdx, rax`, `shl rdx, 5`, `sub rdx, rax`, `lea rax, [rdx+7]`, then
  `add rdi, -1` and `jne .L1`, the add's flags the test; at `.L3`, `ret`.
  hiss translates the loop to a `for` over Lean's legacy range `[0 :
  n.toNat - 0]` in `Id.run do`. `hash_rounds_meets_code`: hiss's
  `hash_rounds` is in `rax`, the arguments in the whole of `rdi` and
  `rsi`. The loop is cut at its head, a cut for each number of rounds done
  (`Cut.loop i` at `gg_function_1.L1`); X86WP's fixpoint asks of each cut's
  region only that every run from it returns or reaches a cut with a
  smaller measure, so the proof is two regions, the entry's and the
  head's, and no induction of its own. At `.loop i`: `i < n`, `rdi` is `n
  - i` as a number, `rax` is the round repeated `i` times (`Nat.repeat`),
  and the entry's `rsp`, callee-saved registers and direction flag are
  kept; the measure is `n - i`. The section below takes it as the template
  for later loop proofs.
- `GooseAsm/Fnv1a.lean`: the first loop over memory. The source,
  `text/fnv1a/fnv1a.goose`, hashes a `const u8[:]` with FNV-1a, `for b in
  data { h = (h ^ b) * 0x100000001b3; }` from the offset basis (`// regen.sh:
  --all`, as `hash_rounds`). goose-goose passes the slice as goose's C passes
  a `gg_slice { void *data; int64_t len; }`, the pointer in `rdi` and the
  length in `rsi`, and counts an index up in `rdx`, both tests signed as the
  `int64_t` is: `mov rax, <basis>`, `xor edx, edx`, `test rsi, rsi`, `jle
  .L3`; at `.L1` `mov r8, <prime>`, `movzx r9d, byte [rdi+rdx]`, `xor rax,
  r9`, `imul rax, r8`, `add rdx, 1`, `cmp rdx, rsi`, `jl .L1`; at `.L3`
  `ret`. hiss translates the slice to its elements, an `Array UInt8`, and the
  loop to a `for b in data` over that array in `Id.run do`, which Lean's
  `Array.forIn_pure_yield_eq_foldl` makes a fold (`fnv1a_eq`).
  `fnv1a_meets_code`: hiss's `fnv1a` of the slice's elements is in `rax`.
  Its contract is the first to read memory (the shape the audit now knows,
  below): `args` reads the length register as goose's `int64_t`, `toInt =
  data.size`; `pre` is the elements as read-only bytes at `rdi`, `rdi ↦ᵣ
  Slice.bytes data`; `acc` makes them readable, `RdOK rdi data.size`; `post`
  gives the same bytes back; the reservation is 0. Nothing is written: a
  read-only cell has no store rule, and `acc` grants no write. The loop is cut
  at its head, a cut per trip done, and at its return; at `.loop i`, `rdx` is
  `i`, `rax` the fold over the first `i` bytes (`prefixHash`), and the
  memory the slice's bytes at `rdi` (the template's memory part, below).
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
  len }` struct, which System V gives `rdi` and `rsi`):
  `goose build -o t main.goose` in `link/`, on Linux x86-64, with nasm and
  CMake installed. The package `proved`'s sidecar names a CMake target, whose
  `CMakeLists.txt` assembles `../../text/add3.asm` and each
  `../../text/<name>/<name>.asm` as ELF with CMake's NASM support: nasm,
  or the assembler the environment variable `ASM_NASM` names when the
  package is first configured. nasm reads a `.note.GNU-stack` section
  before each file (`--before`), so the program's stack is not executable
  and the files stay as the proofs read them. goose-goose names the
  function in each of its files `gg_function_1`, its specialization, so
  `--prefix <name>_` gives each file's symbol its file's name
  (`clamp_i16_gg_function_1`), in the object's symbol table alone: the code
  is the same bytes. The two files of `text/grid_cell` take one prefix,
  `grid_cell_`, which nasm gives to the names they call too, so each zero
  width's call reaches `grid_cell_gg_asm_division_by_zero`, which
  `proved/panic.c` defines as goose-goose's C defines
  `gg_asm_division_by_zero`. `link/panic.sh PROGRAM` runs the program with
  `divide-by-zero grid_cell` and `divide-by-zero grid_cell_at`, the panic
  of the inlined division, and each must end as goose-goose's C ends on a zero
  divisor: nothing on stdout, `goose runtime error: division by zero` on
  stderr, exit status 1. A call of a function outside its file is nasm's
  `call f`, an `R_X86_64_PC32` relocation, which an executable takes (as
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
  MANIFEST, as the MANIFEST's of each file; the prefix of each MANIFEST's
  names is `proved/CMakeLists.txt`'s (none for `text/MANIFEST`, `<name>_`
  for `text/<name>/`). For every file, as the loader maps the program (from
  `PT_LOAD` segments that are not writable, and no `DT_TEXTREL`): its first
  label's symbol is in `.text`, exactly once; from there each instruction
  line's bytes, decoded by Doppio's decoder, are the instruction Graken's
  reader gives for the line, each label where the decoding reaches it; each
  `extern` name is its symbol, and the call or jump that names it lands
  exactly there (the panic routine, `grid_cell_gg_asm_division_by_zero`,
  which is what an `ends`'s `label! "gg_asm_division_by_zero"` stands for);
  a table would be checked byte for byte where its first use reaches. Any
  failure names the file's line and why. With `--corrupt`, `link/corrupt.py`
  then patches copies of each program, finding the bytes with its own
  reading of the ELF file, in four places: `qr_step.asm`'s `rol eax, 16` made
  a rotation by 17, `grid_cell.asm`'s call of the panic routine pointed at
  `grid_cell_at`'s entry, `hash_rounds.asm`'s `jne .L1` one byte short, and
  `fnv1a.asm`'s `movzx r9d, byte [rdi+rdx]` made to read `[rdi+rdx*2]` (its
  SIB byte's scale); the check must fail on each, at that line
  (`qr_step.asm:10`, `grid_cell.asm:34`, `hash_rounds.asm:15`,
  `fnv1a.asm:12`). CI's link job runs both on `t`;
  the link test on a Linux machine runs them on the programs and JIT
  libraries of clang 17 and GCC 14.1, with nasm and with goose-asm.

Every theorem rests on Lean's standard axioms alone (propext,
Classical.choice, Quot.sound); CI checks that.

`./recheck.sh` re-checks every theorem `statements.txt` lists (the nine),
with everything they depend on (9,267 declarations), in checkers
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
  SHA-256 of the Goose source;
- any other definition of GooseAsm its type depends on, in full.

Once for all of them it writes the convention they are stated in, in
full: X86WP's `Contract.Meets` and what it is made of, `Contract.Outcome`,
System V's `Call`, `Ret` and `SavedRegs`, the stack (`StackOK`, `RetCell`,
`Reserve`, `Owned`), the placement (`XInfixAt`), and the memory: the
separation logic `pre`, `post` and the caller's frame are stated in
(`SepProp`, `Satisfies` and `KMatches`, which tie it to Kraken's memory,
`sepConj`, `Disjoint`, `CellDisjoint`, `union`, `emp`, `anyHeap`) and the
read-only bytes a slice's `pre` names (`pointsToBytesRO` by its
equations, `pointsTo8RO`, `singletonRO`). The callee-saved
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
  not negative and below 2^63. Its pointer register is `pre`'s and `acc`'s;
- `pre` and `post` are not exactly, in order, the bytes of each slice
  argument, read-only, where its pointer register points (`rdi ↦ᵣ
  Slice.bytes x.data`), the same pieces in both, or `acc` not exactly read
  access to them (`RdOK rdi x.data.size`); with no slice they are `emp`,
  `emp` and `True`. So a theorem assumes of memory only what its caller's
  slices hold and gives the same bytes back, and writes none of them: a
  read-only cell has no store rule, and `acc` grants no write. A piece more
  (`⌜x.data.size < 100⌝`, or a writable byte at the slice's address, which
  no heap holds beside the read-only one: a `pre` no caller meets), fewer bytes,
  another register, read-write bytes, `post` at the return state's
  register or `emp`, a longer or writable `acc`: all fail;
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
  equation of `v`;
- `ends` is not `False`, nor, for a function that can abort, exactly the
  panic outcome: its four conjuncts, in order, at a routine of the audit's
  list (`panicRoutines`: `gg_asm_division_by_zero`, for
  `Hiss.Abort.divByZero`, printed in `statements.txt`) that a file of the
  code's set calls (`asm_text_nasm_open`'s list). An `ends` outcome need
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
ghost, a pointer field beside the bytes.

`add3` is hand-written: it has no Goose source, so no specification, and
its `res` is written by hand. It is on the audit's list of hand-written
routines (`handWritten` in `Statements.lean`), and a theorem with no Goose
source that is not on the list fails.

The checks leave to the reviewer of the diff: the program (code emitted
afresh has another MANIFEST hash, and its instructions are printed); the
content of a specification, shown by its body and hash; the slice
convention (that goose passes a slice as `{ data, len }` in two
registers, that hiss's `Array UInt8` is the elements, `Slice.bytes`'s
order, and that `[:]1` is a `u8` slice: goose-goose's header gives the
elements' width alone, and `i8` or `bool` elements would need hiss's type
to say so); the narrow-args convention itself, an explicit assumption; the stack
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
wider elements, a slice the function writes, a pointer to a struct, a
vector argument, a result in memory) fails a check by design: extend the
check in `Statements.lean` in the same change, so that it is reviewed
with it, as the `u8` slice was with `fnv1a`.

`text/regen.sh path/to/goose-goose.git@REF path/to/hiss` regenerates each
`text/<name>/` and its `GooseAsm/Spec/<Name>.lean` from the `<name>.goose`
beside it, with a goose-goose built from commit REF (or from a checkout's
working tree, without `@REF`), and lists what changed. goose-goose writes
a file for each function it takes (`-o out.c -s dir <name>.goose` names
them `gg_function_<id>.asm`); regen.sh names each after its function, as
the file's first line names it, and MANIFEST lists them all. The files are
each function as goose-goose takes it on its own (`--leaves`): B2.4's
callers rule keeps in C a function that a caller staying in C would
inline, and each source's `main` stays in C (it prints) and calls its
functions, so under that rule a source ships no file; `--leaves` lifts that
rule alone, as goose-goose's `make bench` times each function. A source
with the line `// regen.sh: --all` takes what `--all` adds too, and each
file `--leaves` writes must come out the same with `--all`. Each file is
written with `--lines`: `%line N+0 asm/text/<name>/<name>.goose` before
each run of instructions from line N of the source, the source named from
the repository's root (`--line-prefix`), so that goose-asm's `-g` line
tables point into the Goose source and no file carries a local path.
Graken's reader takes such a line as an empty one, nasm and goose-asm
assemble the same bytes with it as without, and regen.sh checks that each
`%line` names the file's own source so. Every file is goose-goose
3d553ef's (B2.4, call trees), and every spec is hiss 0.7.0+dev's (the
fork's dev, ce5a3c7; hiss 0.7.3, upstream's release with our merged
fixes, translates every source the same but for its version line, so the
pin stays). Code emitted afresh for the same source changes the MANIFEST's
SHA-256 in the proof's `asm_text_nasm` line and in `statements.txt` and, if
it computes the result another way, the rewrites of the result step; a
translation emitted afresh changes its SHA-256 in `statements.txt`.

## A loop proof, as a template

What `hash_rounds_meets_code` needed, for the loops after it, and what
`fnv1a_meets_code` added for a loop over memory (the last part).

**Which loops can be proved.** A specification is hiss's translation, and
hiss 0.7.0+dev (and 0.7.3, the same) translates:

- `for i in lo..hi` and `for i in n` to Lean's `for` over the legacy range
  `[0 : c]`, `c` the trip count (`hi.toNat - lo.toNat` for 64-bit bounds,
  `Hiss.rangeCount lo hi` of the bounds cast to `Int64` for narrower ones),
  in `Id.run do`, the loop's state a `let mut` and the binding `let i :=
  lo + _h0`, cast to its type. That `for` is `Std.Legacy.Range.forIn'`, a
  structural recursion on a fuel: its equations are there to use. These
  loops can be proved now.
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
count and jumps past the loop (`test rdi, rdi`, `je .L3`), the head `.L1`
is the body, and the back edge tests the flags of the body's last
arithmetic (`add rdi, -1`, `jne .L1`), which X86WP's normaliser gives as
`(rdi - 1#64 == 0#64) = false`. A loop that never reads its binding
counts `hi - lo` down to 0 in a 64-bit register (a narrower count is
zero-extended into it first).

**The cut table and the invariant.** `inductive Cut | entry | loop (i :
Nat)`, a cut at the head for each number of trips done, as Doppio cuts its
loops; `lab` gives the head's label as Graken's reader scopes it,
`gg_function_<id>.L<k>`. The invariant at `.loop i`, `pre`:

- what the entry gave and the code keeps: `rsp = t.rsp`, `SavedRegs t s`,
  `s.df = false`, `Kept t s`, `RdOK rsp 8`;
- the trips' bound, `i < n`: the head is reached only with a trip to go;
- the count register as the trips to go, as a number: `rdi.toNat = n.toNat
  - i`, which `bv_omega` relates to `i` and `n`, and which shows that
  `rdi - 1` neither wraps nor is 0 but at the last trip;
- each register of the loop's state as hiss's state after `i` trips:
  `rax.toBitVec = (Nat.repeat round i h).toBitVec`. Indexing the cut by
  `i`, a ghost, names that state with no existential.

`mem` is the entry's memory assertion, here with nothing to change (a loop
over memory says there what `i` trips have written); `meas` is the trips
to go, `n - i`, and `n + 1` at the entry. The invariant stays in the cut
table: the contract is of the audited shape (arguments in registers, the
result hiss's function), so the statement audit needed no new shape.

**The regions and the tactics.** Each region is `have hk : XInfixAt
blocks.code k := blocks.code_eq ▸ hk` (`asm_blocks`: `xrun` follows a jump
only into a block that starts with its label), `xenter hk`, `obtain` the
cut's facts, `xrun hk`. `xrun` follows the jumps and fall-throughs into
blocks that are not cuts (`.L3`) and stops at a jump into a cut and at
`ret`, one goal for each path, its branch condition an inaccessible
hypothesis (`rename_i`, then `simpa using` makes `(a == b) = false` an
`a ≠ b`). At a jump into the head, `xcut (.loop (i + 1))` leaves three
goals: the invariant (the kept facts reused, the count's by `bv_omega`, the
state's by the step lemma), the memory (`exact hm`) and the measure
(`omega`). At a `ret`, `xend` and the contract's return lemma
(`rounds_ret`), `xsep` for the memory. The step lemma is the body as the
code computes it, `round_toBitVec`: `(round r).toBitVec = r.toBitVec <<< 5
- r.toBitVec + 7#64`, by `BitVec.shiftLeft_eq_mul_twoPow` and `bv_omega`;
`bv_omega` is `omega` on the bits' numbers, on the standard axioms, unlike
`bv_decide`.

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
template's, with `rdx.toNat = i`, `rsi.toInt = data.size` and
`RdOK rdi data.size` (for the read's access) kept.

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
  a record whose `rax` holds `(h ^ b) * 1099511628211#64`, as facts of its
  fields. The kernel most likely unfolds the product's arithmetic where it
  compares the record with the cut's state, before it reduces the
  projections. So rewrite the new register's value to its spec form before
  `xcut` (`rw [hstep]`, `hstep : <the product> = (prefixHash data (i +
  1)).toBitVec`, from the step lemma): the kernel then meets `prefixHash`,
  which does not unfold, and the check takes no time. `hash_rounds`'s `<<<
  5`, `-` and `+ 7` met no such cost.
- A `ret` stepped straight after the trip (`xrun` following the fall-through
  into `.L3`), on the same record: cut the return too (`Cut.done` at `.L3`,
  measure 0), so that `ret` runs on the cut's own state, and the trip's
  last fall-through is an `xcut .done`.

**No lemma was added to Graken or X86WP.** The pinned Graken (138a55b)
reads the load and decodes its bytes (`44 0f b6 0c 17`); the new lemmas
are GooseAsm's: `Slice.lean`, and the module's own specification, step,
read and condition lemmas.

Graken holds Kraken at f354d1e3, where X86WP builds; Kraken's later
byte-based memory model can be brought in when X86WP is ported to it.
