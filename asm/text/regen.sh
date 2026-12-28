#!/bin/sh
# Regenerates what each text/<name>/ pins from its <name>.goose: the .s file
# goose-goose's assembly backend emits for it (the source has one function
# the backend takes), MANIFEST, and hiss's translation,
# GooseAsm/Spec/<Name>.lean; then lists what differs from the commit. A
# changed .s changes MANIFEST's SHA-256, which the proof's asm_text line pins,
# so the proof is then checked again by lake build.
#
#   text/regen.sh path/to/goose-goose path/to/hiss
#
# goose-goose is a stage-1 compiler built from goose-goose.git with make.
# text/qr_step comes from goose-goose b1 8028f7b and hiss 0.7.0+dev (our
# fork's dev branch, 8d3a7cc, ~/Dev/Goose/hiss-dev.git/bin/hiss).
set -e
usage="usage: text/regen.sh path/to/goose-goose path/to/hiss"
gg=$(cd "$(dirname "${1:?$usage}")" && pwd)/$(basename "$1")
hiss=$(cd "$(dirname "${2:?$usage}")" && pwd)/$(basename "$2")
cd "$(dirname "$0")/.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
for src in text/*/*.goose; do
    dir=$(dirname "$src"); name=$(basename "$src" .goose)
    rm -rf "$tmp/s" && mkdir "$tmp/s"
    "$gg" -o "$tmp/out.c" -s "$tmp/s" "$src"
    n=$(ls "$tmp/s" | grep -c '\.s$' || true)
    [ "$n" = 1 ] || { echo "$src: goose-goose emitted $n assembly files, not one" >&2; exit 1; }
    cp "$tmp"/s/*.s "$dir/$name.s"
    (cd "$dir" && shasum -a 256 "$name.s" > MANIFEST)
    mod=$(echo "$name" | awk -F_ '{ for (i = 1; i <= NF; i++) printf "%s", toupper(substr($i, 1, 1)) substr($i, 2) }')
    "$hiss" lean "$src" -o "GooseAsm/Spec/$mod.lean" --namespace "GooseAsm.Spec.$mod" > /dev/null 2>&1
    echo "$dir: MANIFEST sha256 $(shasum -a 256 "$dir/MANIFEST" | cut -c1-64)"
done
git status --short -- text GooseAsm/Spec
