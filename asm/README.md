# goose-lean/asm

Assembly proofs for goose-goose's code, on Graken (github.com/SorinS/goose-graken,
pinned at 97fb504): Kraken's x86-64 semantics with Doppio's program logic X86WP
and its readers, copied with attribution into a fork of our own, and Graken's
own reader of NASM text. And routines proved against contracts. Its own Lake
project (Lean 4.37.1),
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
   `text/<name>/<name>.asm`.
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
   nasm's byte for byte, and the link test passes the same with it.

nasm encodes every line of the five files as written: Doppio's decoder, as
the pinned Graken extends it, reads each line's bytes, from nasm 3.02 at its
default optimization and at `-O0`, back as the instruction the reader gives,
and nasm 2.14.02 writes the same bytes.
A check of a binary against the proved program is Graken's next step (A5).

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
  control flow that goose-goose d19ab72 moves to assembly under its
  eligibility rule (not only with `--all`), each from its own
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
  them against Goose's own code on a million random inputs each:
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
  is the same bytes.

Every theorem rests on Lean's standard axioms alone (propext,
Classical.choice, Quot.sound); CI checks that.

`./recheck.sh` re-checks every theorem `statements.txt` lists (the five),
with everything they depend on (8,672 declarations), in checkers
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
  MANIFEST lists, all checked against the files; the entry label and the
  stack reservation;
- its contract: the ghost structure, and every field, the defaults
  included (`ends`, `acc`);
- its specification: the function of hiss's translation that `res`
  names, with the translation's first line, SHA-256 and body, and the
  SHA-256 of the Goose source;
- any other definition of GooseAsm its type depends on, in full.

Once for all of them it writes the convention they are stated in, in
full: X86WP's `Contract.Meets` and what it is made of, `Contract.Outcome`,
System V's `Call`, `Ret` and `SavedRegs`, the stack (`StackOK`, `RetCell`,
`Reserve`, `Owned`) and the placement (`XInfixAt`). The callee-saved
registers are observed there, not in the contracts: with `r15` dropped
from `SavedRegs` in a copy of Graken (X86WP's call rule, `afterCall_eq`,
needs it, and was admitted with `sorry` for the test), the five theorems,
which make no call, still build on the standard axioms alone, and this
section is the only thing that changes. The rest of the semantics, Kraken's instructions,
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
- the MANIFEST or a file it lists is not the one the proof was built from;
- `args` is not one equation per ghost field, in order, with that
  argument's System V register: the whole register for 64 bits, the low
  half for 32, and the low half zero- or sign-extended for 8 and 16 (the
  narrow-args convention), nothing more;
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
  Goose source, which imports Hiss alone;
- `ends` is not `False`: an `ends` outcome need not return, nor restore
  the callee-saved registers.

`add3` is hand-written: it has no Goose source, so no specification, and
its `res` is written by hand. It is on the audit's list of hand-written
routines (`handWritten` in `Statements.lean`), and a theorem with no Goose
source that is not on the list fails.

The checks leave to the reviewer of the diff: the program (code emitted
afresh has another MANIFEST hash, and its instructions are printed); the
content of a specification, shown by its body and hash; `post`, and what
a piece of `pre` or `acc` says once it reads a register (the checks see
which registers, not what is said of them, so a ghost condition joined
to a register read in one piece passes; all are `emp` and `True` now);
the narrow-args convention itself, an explicit assumption; the stack
reservation, bounded but not fixed; add3's `res`; and the convention, on
a Graken bump.

CI runs `./statements.sh --check` after `lake build`: it writes the
statements again and fails on any difference from the committed file, or
on a failed check. The axiom step and `recheck.sh` take the theorems
`statements.txt` lists (`./statements.sh --list`, which needs no Lean), so
a new proof is checked by all three.

When a statement changes on purpose (a new routine, a contract that reads
memory, a Graken or hiss bump), run `./statements.sh`, review `git diff
statements.txt`, in which every changed line of a type, a contract or the
convention is a change of what is proved, and commit it with the change
that made it. A kind of contract the checks do not know yet (a pointer
argument described by `pre`, a vector argument, a result in memory) fails
a check by design: extend the check in `Statements.lean` in the same
change, so that it is reviewed with it.

`text/regen.sh path/to/goose-goose.git@REF path/to/hiss` regenerates each
`text/<name>/` and its `GooseAsm/Spec/<Name>.lean` from the `<name>.goose`
beside it, with a goose-goose built from commit REF (or from a checkout's
working tree, without `@REF`), and lists what changed. `text/qr_step` is
goose-goose 3a33676's output (`-o out.c -s dir qr_step.goose`, which
names the file `gg_function_1.asm`), `text/well_known_port`,
`text/clamp_i16` and `text/absdiff_u32` are d19ab72's (B2.1, which emits
qr_step's file unchanged), and every spec is hiss 0.7.0+dev's (the fork's
dev, ce5a3c7). Code emitted afresh for the same source changes the MANIFEST's
SHA-256 in the proof's `asm_text_nasm` line and in `statements.txt` and, if
it computes the result another way, the rewrites of the result step; a
translation emitted afresh changes its SHA-256 in `statements.txt`.

Graken holds Kraken at f354d1e3, where X86WP builds; Kraken's later
byte-based memory model can be brought in when X86WP is ported to it.
