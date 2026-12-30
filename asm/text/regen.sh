#!/bin/sh
# Regenerates what each text/<name>/ pins from its <name>.goose: the NASM
# files goose-goose's assembly backend emits for it, one for each function
# the backend takes, each named after its function (<function>.asm, as the
# file's first line names it), MANIFEST, and hiss's translation,
# GooseAsm/Spec/<Name>.lean; then lists what differs from the commit. A
# changed .asm changes MANIFEST's SHA-256, which the proof's asm_text_nasm
# line pins, so the proof is then checked again by lake build.
#
# The files are each function as goose-goose takes it on its own
# (--leaves): its eligibility rules without B2.4's callers rule, which keeps
# in C a function that a caller staying in C would inline; --leaves is how
# goose-goose's make bench times each function, as if its callers had moved
# too. A source with the line `// regen.sh: --all` takes what --all adds
# besides (a function the rules keep in C, a loop say), and every file
# --leaves writes must come out the same with --all. Since B2.5 a source's
# main moves too, its prints islands of C, so that the callers rule lets its
# functions go with it; main is no function a proof is about, and its file
# (the one whose first line names main) is left out.
#
# Each file is written with --lines: before each run of instructions from
# one line N of the Goose source, `%line N+0 asm/text/<name>/<name>.goose`,
# the source named from the repository's root (--line-prefix), so that an
# assembler's line tables (goose-asm -g) point into it and no local path is
# written. Graken's reader takes the line as an empty one (since 572d501),
# and nasm and goose-asm assemble the same bytes with it as without; every
# %line must name the file's own source so.
#
#   text/regen.sh GOOSE_GOOSE path/to/hiss
#
# GOOSE_GOOSE is goose-goose's source, from which a stage-1 compiler is built
# in a temporary directory with goose-goose's make (and the goose on PATH):
#
#   path/to/goose-goose.git@REF   the commit REF (a branch, tag or commit) of
#                                 that repository, taken by git archive
#   path/to/goose-goose.git       that checkout's working tree, as it is
#
# or a stage-1 compiler already built (an executable file).
# Every text/<name>/ comes from goose-goose 0049329 (B2.6: a loop's 64-bit
# constants in registers, short counted loops unrolled and their copies
# folded; symbols gg_<name>_<id> since B2.5), and every translation from
# hiss 0.7.0+dev (the dev branch of github.com/SorinS/hiss, ce5a3c7).
set -e
usage="usage: text/regen.sh path/to/goose-goose.git[@REF] path/to/hiss"
src=${1:?$usage}
hiss=$(cd "$(dirname "${2:?$usage}")" && pwd)/$(basename "$2")
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
case $src in
*@*)
    repo=${src%@*}; ref=${src##*@}
    echo "goose-goose: $ref = $(git -C "$repo" rev-parse --short "$ref^{commit}") of $repo"
    mkdir "$tmp/gg" && git -C "$repo" archive "$ref" | tar -x -C "$tmp/gg"
    make -s -C "$tmp/gg" stage1 > /dev/null; gg=$tmp/gg/build/stage1 ;;
*)
    if [ -d "$src" ]; then
        echo "goose-goose: the working tree of $src ($(git -C "$src" describe --always --dirty 2>/dev/null || echo 'not a git checkout'))"
        mkdir "$tmp/gg" && (cd "$src" && tar -c --exclude=./.git --exclude=./build .) | tar -x -C "$tmp/gg"
        make -s -C "$tmp/gg" stage1 > /dev/null; gg=$tmp/gg/build/stage1
    else
        gg=$(cd "$(dirname "$src")" && pwd)/$(basename "$src")
        [ -x "$gg" ] || { echo "$usage" >&2; exit 2; }
        echo "goose-goose: the stage-1 compiler $gg"
    fi ;;
esac
cd "$(dirname "$0")/.."
lines="--lines --line-prefix=text/=asm/text/"
# leave_main DIR: removes main's file from DIR, if goose-goose wrote one.
leave_main() {
    for f in "$1"/*.asm; do
        [ -e "$f" ] || continue
        if sed -n '1p' "$f" | grep -q '^; goose-goose: main('; then rm -f "$f"; fi
    done
}
for src in text/*/*.goose; do
    dir=$(dirname "$src"); name=$(basename "$src" .goose)
    rm -rf "$tmp/s" "$tmp/a" && mkdir "$tmp/s" "$tmp/a"
    "$gg" -o "$tmp/out.c" -s "$tmp/s" --leaves $lines "$src"
    leave_main "$tmp/s"
    out=$tmp/s
    if grep -q '^// regen.sh: --all' "$src"; then
        "$gg" -o "$tmp/out.c" -s "$tmp/a" --all $lines "$src"
        leave_main "$tmp/a"
        for f in "$tmp"/s/*.asm; do
            [ -e "$f" ] || continue
            cmp -s "$f" "$tmp/a/$(basename "$f")" ||
                { echo "$src: $(basename "$f"), which --leaves writes, comes out otherwise with --all" >&2; exit 1; }
        done
        out=$tmp/a
    fi
    n=$(ls "$out" | grep -c '\.asm$' || true)
    [ "$n" -ge 1 ] || { echo "$src: goose-goose emitted no assembly file" >&2; exit 1; }
    named=$(echo "asm/$src" | sed 's/[].[*^$\\]/\\&/g')
    for f in "$out"/*.asm; do
        grep -q '^%line ' "$f" || { echo "$src: $(basename "$f"): no %line line" >&2; exit 1; }
        if grep '^%line ' "$f" | grep -v -x "%line [0-9][0-9]*+0 $named" > "$tmp/bad"; then
            echo "$src: $(basename "$f"): a %line that does not name asm/$src:" >&2
            cat "$tmp/bad" >&2; exit 1
        fi
    done
    rm -f "$dir"/*.asm
    for f in "$out"/*.asm; do
        fn=$(sed -n '1s/^; goose-goose: \([A-Za-z_][A-Za-z0-9_]*\)(.*/\1/p' "$f")
        [ -n "$fn" ] || { echo "$src: $(basename "$f"): no '; goose-goose: f(...)' first line" >&2; exit 1; }
        [ ! -e "$dir/$fn.asm" ] || { echo "$src: two files for $fn" >&2; exit 1; }
        cp "$f" "$dir/$fn.asm"
    done
    (cd "$dir" && ls | grep '\.asm$' | LC_ALL=C sort | while read -r f; do shasum -a 256 "$f"; done > MANIFEST)
    mod=$(echo "$name" | awk -F_ '{ for (i = 1; i <= NF; i++) printf "%s", toupper(substr($i, 1, 1)) substr($i, 2) }')
    "$hiss" lean "$src" -o "GooseAsm/Spec/$mod.lean" --namespace "GooseAsm.Spec.$mod" > /dev/null 2>&1
    echo "$dir: MANIFEST sha256 $(shasum -a 256 "$dir/MANIFEST" | cut -c1-64)"
done
git status --short -- text GooseAsm/Spec
