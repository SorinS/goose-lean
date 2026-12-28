#!/bin/sh
# Re-checks the assembly theorems, with everything they depend on, in two
# checkers independent of Lean's own kernel that ship with the toolchain:
# con-leche (written in Lean, with a Lean proof that it never accepts a proof
# of False) and con-ron (in Rust). lean4export writes the theorems' closure;
# both read it in their --verified mode, which accepts only Lean's three
# standard axioms. Run after lake build.
#
#   ./recheck.sh [export.ndjson]
set -e
cd "$(dirname "$0")"
out=${1:-.lake/recheck.ndjson}
bin=$(lake env lean --print-prefix)/bin
lake env "$bin/leanexport" GooseAsm -- \
    GooseAsm.Add3.add3_meets_code \
    GooseAsm.QrStep.qr_step_meets_code > "$out"
"$bin/con-leche" "$out"
"$bin/con-ron" "$out"
