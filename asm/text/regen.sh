#!/bin/sh
# Regenerates what each text/<name>/ pins from its <name>.goose: the NASM
# files goose-goose's assembly backend emits for it, one for each function
# the backend takes, each named after its function (<function>.asm, as the
# file's first line names it), MANIFEST, and hiss's translation,
# GooseAsm/Spec/<Name>.lean; then lists what differs from the commit. A
# changed .asm changes MANIFEST's SHA-256, which the proof's asm_text_nasm
# line pins, so the proof is then checked again by lake build.
#
# The files are what the eligibility rule ships. A source with the line
# `// regen.sh: --all` takes what --all adds besides (a function the rule
# keeps in C), and every file the rule ships must come out the same with
# --all.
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
# text/qr_step comes from goose-goose 3a33676, text/clamp_i16,
# text/well_known_port and text/absdiff_u32 from goose-goose d19ab72 (B2.1,
# control flow), and text/grid_cell from goose-goose dce818b (B2.2, calls and
# division: grid_cell.asm as the rule ships it, grid_cell_at.asm with --all),
# each of which emits the earlier files unchanged; all of them from hiss
# 0.7.0+dev (the dev branch of github.com/SorinS/hiss, ce5a3c7).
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
for src in text/*/*.goose; do
    dir=$(dirname "$src"); name=$(basename "$src" .goose)
    rm -rf "$tmp/s" "$tmp/a" && mkdir "$tmp/s" "$tmp/a"
    "$gg" -o "$tmp/out.c" -s "$tmp/s" "$src"
    out=$tmp/s
    if grep -q '^// regen.sh: --all' "$src"; then
        "$gg" -o "$tmp/out.c" -s "$tmp/a" --all "$src"
        for f in "$tmp"/s/*.asm; do
            [ -e "$f" ] || continue
            cmp -s "$f" "$tmp/a/$(basename "$f")" ||
                { echo "$src: $(basename "$f"), which the rule ships, comes out otherwise with --all" >&2; exit 1; }
        done
        out=$tmp/a
    fi
    n=$(ls "$out" | grep -c '\.asm$' || true)
    [ "$n" -ge 1 ] || { echo "$src: goose-goose emitted no assembly file" >&2; exit 1; }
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
