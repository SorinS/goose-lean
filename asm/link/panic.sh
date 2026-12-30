#!/bin/sh
# panic.sh PROGRAM...: the panic paths of the proved files, against the C's
# panics. goose-goose's C ends a program that divides by zero, or indexes past
# a slice's length, with gg_fail: "goose runtime error: division by zero" or
# "goose runtime error: array index out of bounds" on stderr, exit status 1.
# PROGRAM divide-by-zero grid_cell calls grid_cell.asm with a zero width,
# PROGRAM divide-by-zero grid_cell_at calls grid_cell_at.asm, into which
# goose-goose inlined grid_cell's division, and PROGRAM index-out-of-bounds
# xor_into calls xor_into.asm with a src shorter than its dst, and PROGRAM
# index-out-of-bounds quarter_round calls quarter_round.asm with an index of
# 16; each must end that way, with nothing on stdout. PROGRAM is the command that runs
# main.goose's program: ./t, or goose run main.goose --, which notes on
# stderr first that it builds the package ("building the package ..."): the
# compiler's lines, not the program's.
set -u
status=0
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# panic WHAT WHICH MESSAGE DESC PROGRAM...: PROGRAM WHAT WHICH must end in the
# C's panic with MESSAGE.
panic() {
    what=$1; which=$2; message=$3; desc=$4; shift 4
    printf 'goose runtime error: %s\n' "$message" > "$tmp/expected"
    "$@" "$what" "$which" > "$tmp/out" 2> "$tmp/err"
    code=$?
    tail -n 1 "$tmp/err" > "$tmp/last"
    sed '$d' "$tmp/err" | grep -v '^building the package ' > "$tmp/other"
    if [ $code = 1 ] && [ ! -s "$tmp/out" ] && [ ! -s "$tmp/other" ] && cmp -s "$tmp/last" "$tmp/expected"; then
        echo "$which, $desc: the C's panic, $(cat "$tmp/last"), exit status 1"
    else
        echo "$which, $desc: exit status $code, not the C's panic"
        echo "  stdout:"; sed 's/^/    /' "$tmp/out"
        echo "  stderr:"; sed 's/^/    /' "$tmp/err"
        status=1
    fi
}
for which in grid_cell grid_cell_at; do
    panic divide-by-zero $which "division by zero" "a zero width" "$@"
done
panic index-out-of-bounds xor_into "array index out of bounds" "a src shorter than its dst" "$@"
panic index-out-of-bounds quarter_round "array index out of bounds" "an index of 16" "$@"
exit $status
