# goose-lean/asm

Assembly proofs for goose-goose's code, on Graken (github.com/SorinS/goose-graken):
Kraken's x86-64 semantics with Doppio's program logic X86WP and its readers,
copied with attribution into a fork of our own. And routines proved against
contracts. Its own Lake project (Lean 4.37.1),
separate from goose-lean's metatheory, which keeps its no-dependency rule.
hiss's Lean library is a dependency, from the dev branch of our fork
(github.com/SorinS/hiss, 0.7.0 with our unmerged fixes, `0.7.0+dev`): the
specifications are that hiss's translations of the Goose sources.

```bash
lake build              # Kraken, X86WP, AsmRead, hiss, and the proofs in GooseAsm/
```

- `text/`: the assembly the proofs are about. Each `MANIFEST` pins its files
  by SHA-256, and `allowed-instructions.tsv` is Doppio's list of instruction
  forms (519cff1, unchanged): a file may use only the forms marked `allowed`.
- `GooseAsm/Add3.lean`: `add3(a) = a + 3`, hand-written, the first routine
  through the pipeline. `asm_text` reads `text/add3.s` when the module
  builds, and the proof steps through that file's own program
  (`text.fn.add3`), so there is no second copy of the code.
  `add3_meets_code` proves it meets its contract (SysV: no memory,
  `rax = a + 3`, callee-saved registers kept).
- `GooseAsm/QrStep.lean`: the first routine goose-goose emitted. One Goose
  source, `text/qr_step/qr_step.goose` (a step of ChaCha20's quarter round on
  `u32`), read by two tools: goose-goose's assembly backend compiled it to
  `text/qr_step/qr_step.s`, and hiss translated it to
  `GooseAsm/Spec/QrStep.lean`. `qr_step_meets_code` proves the emitted code
  returns hiss's `qr_step` in `rax`, assuming only the low halves of the
  argument registers, as SysV allows.
- `link/`: a Goose program linking the proved files themselves (the package
  `proved`'s sidecar names `../../text/add3.s` and
  `../../text/qr_step/qr_step.s`) and checking them against Goose's own
  code on a million random inputs each: `goose build -o t main.goose` in
  `link/`, on Linux x86-64.

Every theorem rests on Lean's standard axioms alone (propext,
Classical.choice, Quot.sound); CI checks that.

`./recheck.sh` re-checks both theorems, with everything they depend on
(8,358 declarations), in checkers independent of Lean's own kernel:
con-leche and con-ron, which ship with the toolchain (con-leche with a Lean
proof that it never accepts a proof of False), and on x86-64 Linux Doppio,
whose own machine code is proved: its binary is fetched at a pinned commit
and refused unless its SHA-256 is the one theorem `Doppio.sound` names. The
script also checks that the export holds both theorems, since `leanexport`
exits 0 for a name it doesn't know. CI runs it after `lake build`.

`text/regen.sh path/to/goose-goose path/to/hiss` regenerates each
`text/<name>/` and its `GooseAsm/Spec/<Name>.lean` from the `<name>.goose`
beside it and lists what changed. `text/qr_step` is goose-goose b1 8028f7b's
output (`-o out.c -s dir qr_step.goose`, which names the file
`gg_function_1.s`) and hiss 0.7.0+dev's (the fork's dev, ce5a3c7).

Graken holds Kraken at f354d1e3, where X86WP builds; Kraken's later
byte-based memory model can be brought in when X86WP is ported to it.
