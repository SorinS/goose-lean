#!/bin/sh
# Writes statements.txt: what every *_meets_code theorem of GooseAsm claims, as
# Lean elaborates it (Statements.lean), with checks of each claim's shape. A
# change to statements.txt is a change of what is proved: review it, and commit
# it together with the change that made it. It reads the built modules, so it
# runs lake build first (its log shown only if it fails).
#
#   ./statements.sh            writes statements.txt
#   ./statements.sh --check    fails if statements.txt is not what the theorems
#                              state, or a check fails (CI)
#   ./statements.sh --list     the theorems, one per line, read from
#                              statements.txt (needs no Lean)
set -e
cd "$(dirname "$0")"
build() { log=$(lake build 2>&1) || { echo "$log" >&2; exit 1; }; }
case "${1:-}" in
"")
    build
    lake env lean Statements.lean ;;
--check)
    build
    tmp=$(mktemp); trap 'rm -f "$tmp"' EXIT
    status=0
    STATEMENTS_OUT=$tmp lake env lean Statements.lean || status=$?
    if ! diff -u statements.txt "$tmp"; then
        echo "statements.sh: statements.txt is not what the theorems state (diff above)." >&2
        echo "A change of a statement must be reviewed, and committed together with the new" >&2
        echo "statements.txt, which ./statements.sh writes." >&2
        status=1
    fi
    exit $status ;;
--list)
    names=$(sed -n 's/^== theorem //p' statements.txt)
    [ -n "$names" ] || { echo "statements.sh: no theorem in statements.txt" >&2; exit 1; }
    echo "$names" ;;
*)
    echo "usage: ./statements.sh [--check | --list]" >&2; exit 2 ;;
esac
