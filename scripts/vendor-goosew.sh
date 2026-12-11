#!/bin/sh
# Copies goosew, goose-to-wasm's self-hosted Goose compiler, into
# third_party/goosew at a given commit: the compiler's sources (selfhost/),
# its standard library (stdlib/), the C runtime headers it embeds (native/,
# less its tests) and the licence. Not the rest of goose-to-wasm (benchmark
# results, Wasm hosts, the Rust AOT backend, the bootstrap seed).
#
#   scripts/vendor-goosew.sh [CLONE [COMMIT]]
#
# CLONE is a local clone of https://github.com/mewhhaha/goose-to-wasm
# (default ../goose-to-wasm.git beside this repository), COMMIT what to copy
# (default its HEAD). Only committed files are read, so local changes in the
# clone do not matter. Commit the result with the commit it names.
#
# Our patches, third_party/goosew/patches/*.patch (git format-patch files
# made on goose-to-wasm; VENDORED.md lists them), are applied on top in name
# order, their parts outside what is vendored (tests/) left out. The script
# stops if one does not apply: the patch then needs a rebase on COMMIT, or
# has landed upstream and is to be deleted.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
clone=${1:-$root/../goose-to-wasm.git}
commit=$(git -C "$clone" rev-parse "${2:-HEAD}")
date=$(git -C "$clone" show -s --format=%cs "$commit")
dest=$root/third_party/goosew

# Keep our own files (VENDORED.md, selfhost/main.build, patches/) across the
# refresh.
keep=$(mktemp -d)
cp "$dest/VENDORED.md" "$keep/" 2>/dev/null || true
cp "$dest/selfhost/main.build" "$keep/" 2>/dev/null || true
cp -R "$dest/patches" "$keep/patches" 2>/dev/null || true
rm -rf "$dest"
mkdir -p "$dest"
git -C "$clone" archive "$commit" selfhost stdlib native LICENSE | tar -x -C "$dest"
rm -rf "$dest/selfhost/results" "$dest/native/tests" "$dest/native/pack.py"
cp "$keep/VENDORED.md" "$dest/" 2>/dev/null || true
cp "$keep/main.build" "$dest/selfhost/" 2>/dev/null || true
cp -R "$keep/patches" "$dest/patches" 2>/dev/null || true
rm -rf "$keep"

# Our patches, on top.
for patch in "$dest"/patches/*.patch; do
    [ -f "$patch" ] || continue
    git -C "$root" apply --directory=third_party/goosew \
        --include='third_party/goosew/selfhost/*' --include='third_party/goosew/stdlib/*' \
        --include='third_party/goosew/native/*' "$patch" ||
        { echo "third_party/goosew: $(basename "$patch") does not apply on $commit" >&2; exit 1; }
    echo "third_party/goosew: applied $(basename "$patch")"
done

# The pin, in VENDORED.md's first lines.
if [ -f "$dest/VENDORED.md" ]; then
    sed -i.bak -e "s/^Commit: .*/Commit: $commit ($date)/" "$dest/VENDORED.md" && rm "$dest/VENDORED.md.bak"
fi
echo "third_party/goosew: goose-to-wasm $commit ($date)"
