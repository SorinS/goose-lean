# Vendored from Doppio

These files are copied unchanged from Doppio (https://github.com/leanprover/doppio)
at commit 519cff12133ef034313107a7b46c8822be52f905, under its licence (LICENSE, Apache-2.0; THIRD-PARTY-NOTICES.md):

- X86WP.lean, X86WP/: the program logic over Kraken's x86-64 semantics (rules
  for instructions, calls and loops; contracts; the xstep tactic).
- AsmRead.lean, AsmRead/: reading pinned assembly text through Kraken's parser.
- ConLecheStatement/Heap.lean, ConLecheStatement/KrakenWP/{Host,Infix}.lean:
  the three statement modules X86WP imports.
- ../../text/allowed-instructions.tsv: tools/asmread/allowed-instructions.tsv,
  the instruction forms AsmRead accepts (SHA-256 cf9263a9...cceea).

Doppio builds them against Kraken f354d1e3, and so does goose-lean's asm/.
Kraken's later byte-based memory model (Mem.loadBytes, BitVec.ofBytes) breaks
X86WP/Operand.lean; porting them is follow-up work.
