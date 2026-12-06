#!/bin/sh
# Builds goosew from third_party/goosew with upstream goose (v2026.5 or
# later on PATH, or GOOSE=...), into bin/goosew, with bin/stdlib beside it,
# where goosew looks for its standard library.
#
#   scripts/build-goosew.sh [-O0|-O1|-O2]     (default -O2; 1.5 to 2.5 min)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
goose=${GOOSE:-goose}
mkdir -p "$root/bin"
"$goose" build "${1:--O2}" -o "$root/bin/goosew" "$root/third_party/goosew/selfhost/main.goose"
ln -sfn ../third_party/goosew/stdlib "$root/bin/stdlib"
"$root/bin/goosew" --version
