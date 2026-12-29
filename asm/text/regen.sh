#!/bin/sh
# Regenerates what each text/<name>/ pins from its <name>.goose: the NASM
# file goose-goose's assembly backend emits for it (the source has one
# function the backend takes), MANIFEST, and hiss's translation,
# GooseAsm/Spec/<Name>.lean; then lists what differs from the commit. A
# changed .asm changes MANIFEST's SHA-256, which the proof's asm_text_nasm
# line pins, so the proof is then checked again by lake build.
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
# text/qr_step comes from goose-goose 3a33676, and text/clamp_i16,
# text/well_known_port and text/absdiff_u32 from goose-goose d19ab72 (B2.1,
# control flow), which emits qr_step's file unchanged; all of them from hiss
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
    rm -rf "$tmp/s" && mkdir "$tmp/s"
    "$gg" -o "$tmp/out.c" -s "$tmp/s" "$src"
    n=$(ls "$tmp/s" | grep -c '\.asm$' || true)
    [ "$n" = 1 ] || { echo "$src: goose-goose emitted $n assembly files, not one" >&2; exit 1; }
    cp "$tmp"/s/*.asm "$dir/$name.asm"
    (cd "$dir" && shasum -a 256 "$name.asm" > MANIFEST)
    mod=$(echo "$name" | awk -F_ '{ for (i = 1; i <= NF; i++) printf "%s", toupper(substr($i, 1, 1)) substr($i, 2) }')
    "$hiss" lean "$src" -o "GooseAsm/Spec/$mod.lean" --namespace "GooseAsm.Spec.$mod" > /dev/null 2>&1
    echo "$dir: MANIFEST sha256 $(shasum -a 256 "$dir/MANIFEST" | cut -c1-64)"
done
git status --short -- text GooseAsm/Spec
