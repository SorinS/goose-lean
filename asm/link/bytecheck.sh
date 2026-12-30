#!/usr/bin/env bash
# bytecheck.sh [--corrupt] PROGRAM...: Graken's byte check (A5) of each PROGRAM
# that links the proved files (t, which goose build writes, or the JIT library
# goose run loads): the bytes of every proved function in it must decode, by
# Doppio's decoder, to exactly the instructions its theorem is about, each
# label where its proof puts it, every call outside its file must land on
# that function's symbol, and every table must be there byte for byte.
#
# The proved files are statements.txt's: each theorem's `code:` line names the
# MANIFEST its asm_text_nasm line reads and that line's SHA-256 pin, which the
# check requires of the MANIFEST, as it requires the MANIFEST's of each file.
# The prefix of each MANIFEST's global and extern names is proved/CMakeLists.txt's:
# none for text/MANIFEST, <name>_ for text/<name>/MANIFEST.
#
# The check is byte_check from the Graken commit asm/ pins (lake build
# graken/byte_check in asm/), or BYTE_CHECK=path. With --corrupt, corrupt.py
# then patches copies of each PROGRAM, one byte of a proved function and one
# call pointed elsewhere, and requires the check to fail on each, naming the
# line. Exits nonzero if any check fails.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
asm=$(dirname "$here")
corrupt=0
if [ "${1:-}" = --corrupt ]; then corrupt=1; shift; fi
[ $# -ge 1 ] || { echo "usage: link/bytecheck.sh [--corrupt] PROGRAM..." >&2; exit 2; }
check=${BYTE_CHECK:-}
if [ -z "$check" ]; then
    (cd "$asm" && lake build -q graken/byte_check) >&2
    check=$asm/.lake/packages/graken/.lake/build/bin/byte_check
fi
args=()
while read -r manifest pin; do
    dir=$(dirname "$manifest")
    [ "$dir" = text ] || args+=(--prefix "${dir#text/}_")
    args+=(--sha256 "$pin" "$manifest")
done < <(sed -n 's/^  code: .*, read by asm_text_nasm\(_open\)\{0,1\} from \(text\/[^ ]*MANIFEST\), sha256 \([0-9a-f]\{64\}\)$/\2 \3/p' \
    "$asm/statements.txt" | sort -u)
[ ${#args[@]} -gt 0 ] || { echo "bytecheck.sh: statements.txt names no MANIFEST" >&2; exit 1; }
progs=()
for prog in "$@"; do progs+=("$(cd "$(dirname "$prog")" && pwd)/$(basename "$prog")"); done
# from asm/, so that the check names each file's line as text/<name>/<file>.asm:N
cd "$asm"
status=0
for prog in "${progs[@]}"; do
    echo "== byte_check $prog"
    "$check" "$prog" "${args[@]}" || status=1
    if [ $corrupt = 1 ]; then
        echo "== corrupted copies of $prog"
        python3 "$here/corrupt.py" "$prog" "$check" "${args[@]}" || status=1
    fi
done
exit $status
