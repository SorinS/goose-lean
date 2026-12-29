#!/bin/sh
# panic.sh PROGRAM...: the zero divisor's path of the proved division, against
# the C's panic. goose-goose's C ends a program that divides by zero with
# gg_fail: "goose runtime error: division by zero" on stderr, exit status 1.
# PROGRAM divide-by-zero grid_cell calls grid_cell.asm with a zero width, and
# PROGRAM divide-by-zero grid_cell_at calls grid_cell_at.asm, into which
# goose-goose inlined grid_cell's division; each must end that way, with
# nothing on stdout. PROGRAM is the
# command that runs main.goose's program: ./t, or goose run main.goose --,
# which notes on stderr first that it builds the package ("building the
# package ..."): the compiler's lines, not the program's.
set -u
status=0
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
printf 'goose runtime error: division by zero\n' > "$tmp/expected"
for which in grid_cell grid_cell_at; do
    "$@" divide-by-zero $which > "$tmp/out" 2> "$tmp/err"
    code=$?
    tail -n 1 "$tmp/err" > "$tmp/last"
    sed '$d' "$tmp/err" | grep -v '^building the package ' > "$tmp/other"
    if [ $code = 1 ] && [ ! -s "$tmp/out" ] && [ ! -s "$tmp/other" ] && cmp -s "$tmp/last" "$tmp/expected"; then
        echo "$which, a zero width: the C's panic, $(cat "$tmp/last"), exit status 1"
    else
        echo "$which, a zero width: exit status $code, not the C's panic"
        echo "  stdout:"; sed 's/^/    /' "$tmp/out"
        echo "  stderr:"; sed 's/^/    /' "$tmp/err"
        status=1
    fi
done
exit $status
