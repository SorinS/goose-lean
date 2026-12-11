#!/bin/sh
# Times kernels.goose's exports through a C harness (bench.c), built from
# one compiler's C with cc -O2: the measurements of docs/goosew.md 3.4.
#
#   examples/goosew/bench/run.sh                 # bin/goosew
#   examples/goosew/bench/run.sh /path/to/goosew # another goosew
#   examples/goosew/bench/run.sh up              # upstream goose (on PATH)
#
# Prints, per kernel, the minimum and the median of 9 timed runs in ns per
# element and a hash of the results, which is the same for every compiler.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
comp=${1:-$here/../../../bin/goosew}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp "$here/kernels.goose" "$here/bench.c" .
if [ "$comp" = up ]; then
  goose -o k.c kernels.goose --standalone --header k.h 2>/dev/null
  cc -std=gnu11 -O2 -DUP '-DHEADER="k.h"' bench.c k.c -o bench -lm -pthread
else
  "$comp" kernels.goose --target c -O2 --standalone --header k.h -o k.c
  cc -std=gnu11 -O2 '-DHEADER="k.h"' bench.c k.c -o bench -lm -lpthread
fi
./bench
