# goose-lean/asm

Assembly proofs for goose-goose's code: Kraken's x86-64 semantics, Doppio's
program logic X86WP (vendored in `third_party/doppio`, see VENDORED.md), and
routines proved against contracts. Its own Lake project (Lean 4.37.0),
separate from goose-lean's metatheory, which keeps its no-dependency rule.

```bash
lake build              # Kraken, X86WP, AsmRead, and the proofs in GooseAsm/
```

- `text/`: the assembly the proofs are about. `MANIFEST` pins each file by
  SHA-256, and `allowed-instructions.tsv` lists the instruction forms (rows
  from Doppio's list) a file may use.
- `GooseAsm/Add3.lean`: `add3(a) = a + 3`, the first routine through the
  pipeline. `asm_text` reads `text/add3.s` when the module builds, and the
  proof steps through that file's own program (`text.fn.add3`), so there is
  no second copy of the code. `add3_meets_code` proves it meets its contract
  (SysV: no memory, `rax = a + 3`, callee-saved registers kept), resting only
  on Lean's standard axioms.
- `link/`: a Goose program linking the proved files themselves (the package
  `proved`'s sidecar names `../../text/add3.s`) and checking them against
  Goose references: `goose build -o t link/main.goose` on Linux x86-64.

Kraken is pinned at Doppio's commit, f354d1e3, where X86WP builds. Kraken's
current main has a byte-based memory model that X86WP must be ported to.
