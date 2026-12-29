# goose-lean/asm

Assembly proofs for goose-goose's code, on Graken (github.com/SorinS/goose-graken,
pinned at cec3999): Kraken's x86-64 semantics with Doppio's program logic X86WP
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
   it against Goose's own code. Another assembler can take nasm's place
   through `ASM_NASM` (goose-asm, once it writes ELF).

nasm encodes every line of both files as written: Doppio's decoder reads
each line's bytes, from nasm 3.02 at its default optimization and at `-O0`,
back as the instruction the reader gives, and nasm 2.14.02 writes the same
bytes. A check of a binary against the proved program is Graken's next step
(A5).

- `text/`: the assembly the proofs are about, in NASM syntax. Each
  `MANIFEST` pins its files by SHA-256, and `allowed-instructions.tsv` is
  Graken cec3999's list of instruction forms (its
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
- `link/`: a Goose program linking the proved files themselves and checking
  them against Goose's own code on a million random inputs each:
  `goose build -o t main.goose` in `link/`, on Linux x86-64, with nasm and
  CMake installed. The package `proved`'s sidecar names a CMake target, whose
  `CMakeLists.txt` assembles `../../text/add3.asm` and
  `../../text/qr_step/qr_step.asm` as ELF with CMake's NASM support: nasm,
  or the assembler the environment variable `ASM_NASM` names when the
  package is first configured. nasm reads a `.note.GNU-stack` section
  before each file (`--before`), so the program's stack is not executable
  and the files stay as the proofs read them.

Every theorem rests on Lean's standard axioms alone (propext,
Classical.choice, Quot.sound); CI checks that.

`./recheck.sh` re-checks both theorems, with everything they depend on
(8,450 declarations), in checkers independent of Lean's own kernel:
con-leche and con-ron, which ship with the toolchain (con-leche with a Lean
proof that it never accepts a proof of False), and on x86-64 Linux Doppio,
whose own machine code is proved: its binary is fetched at a pinned commit
and refused unless its SHA-256 is the one theorem `Doppio.sound` names. The
script also checks that the export holds both theorems, since `leanexport`
exits 0 for a name it doesn't know. CI runs it after `lake build`.
`./recheck.sh --doppio export.ndjson` runs Doppio alone on an export written
elsewhere, on an x86-64 Linux machine that needs no Lean.

`text/regen.sh path/to/goose-goose.git@REF path/to/hiss` regenerates each
`text/<name>/` and its `GooseAsm/Spec/<Name>.lean` from the `<name>.goose`
beside it, with a goose-goose built from commit REF (or from a checkout's
working tree, without `@REF`), and lists what changed. `text/qr_step` is
goose-goose 3a33676's output (`-o out.c -s dir qr_step.goose`, which
names the file `gg_function_1.asm`) and hiss 0.7.0+dev's (the fork's dev,
ce5a3c7). Code emitted afresh for the same source changes the MANIFEST's
SHA-256 in the proof's `asm_text_nasm` line and, if it computes the result
another way, the rewrites of the result step.

Graken holds Kraken at f354d1e3, where X86WP builds; Kraken's later
byte-based memory model can be brought in when X86WP is ported to it.
