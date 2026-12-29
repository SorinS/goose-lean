#!/bin/sh
# Re-checks the assembly theorems, with everything they depend on, in checkers
# independent of Lean's own kernel. lean4export writes the theorems' closure,
# and each checker must accept it:
#
# - con-leche (written in Lean, with a Lean proof that it never accepts a
#   proof of False) and con-ron (in Rust), which ship with the toolchain, in
#   their --verified mode, which accepts only Lean's three standard axioms;
# - Doppio, on x86-64 Linux only: a checker whose own machine code is proved
#   (theorem Doppio.sound names the SHA-256 of its binary), fetched at a
#   pinned commit and refused unless its SHA-256 is that one.
#
# Run after lake build. With --doppio, Doppio alone checks an export written
# elsewhere (on a Mac, say), on an x86-64 Linux machine that needs no Lean.
#
#   ./recheck.sh [export.ndjson]
#   ./recheck.sh --doppio export.ndjson
set -e
mode=all
if [ "${1:-}" = --doppio ]; then
    mode=doppio; shift
    [ $# = 1 ] || { echo "usage: ./recheck.sh --doppio export.ndjson" >&2; exit 2; }
fi
# A path given is the caller's; the default is in this directory's .lake.
if [ $# -gt 0 ]; then case $1 in /*) out=$1 ;; *) out=$PWD/$1 ;; esac; fi
cd "$(dirname "$0")"
out=${out:-.lake/recheck.ndjson}
theorems="GooseAsm.Add3.add3_meets_code GooseAsm.QrStep.qr_step_meets_code
    GooseAsm.WellKnownPort.well_known_port_meets_code GooseAsm.ClampI16.clamp_i16_meets_code
    GooseAsm.AbsdiffU32.absdiff_u32_meets_code"
if [ $mode = all ]; then
    bin=$(lake env lean --print-prefix)/bin
    lake env "$bin/leanexport" GooseAsm -- $theorems > "$out"
fi
# leanexport exits 0 even for a name it does not know, writing an export
# without it, which every checker accepts: the theorems must be in it.
for name in $theorems; do
    name=${name##*.}
    grep -q "\"$name\"" "$out" || { echo "recheck.sh: $name is not in $out" >&2; exit 1; }
done
if [ $mode = all ]; then
    "$bin/con-leche" "$out"
    "$bin/con-ron" "$out"
fi

commit=519cff12133ef034313107a7b46c8822be52f905
digest=ad803a392c206e5ace44983dac0fac5e2b6b59371b280e47b41e69c58fa17bfa
if [ "$(uname -sm)" != "Linux x86_64" ]; then
    [ $mode = all ] || { echo "doppio: runs on x86-64 Linux only" >&2; exit 1; }
    echo "doppio: runs on x86-64 Linux only; not run here"
    exit 0
fi
mkdir -p .lake
doppio=.lake/doppio-$commit
if [ ! -x "$doppio" ]; then
    curl -fsSL -o "$doppio.part" \
        "https://raw.githubusercontent.com/leanprover/doppio/$commit/checker/bin/doppio"
    have=$(sha256sum "$doppio.part" | cut -c1-64)
    [ "$have" = "$digest" ] || { echo "doppio: SHA-256 $have, not $digest" >&2; rm -f "$doppio.part"; exit 1; }
    chmod +x "$doppio.part" && mv "$doppio.part" "$doppio"
fi
"$doppio" "$out"
echo "doppio: accepted"
