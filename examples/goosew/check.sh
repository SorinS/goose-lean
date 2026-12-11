#!/bin/sh
# Runs the commands of docs/goosew.md on the examples here and checks what
# they print, in a scratch directory. Steps whose tools are missing are
# skipped and say so.
#
#   examples/goosew/check.sh
#
# GOOSEW: goosew (default bin/goosew; scripts/build-goosew.sh builds it).
# GOOSE: upstream goose (default goose on PATH).
# GOOSE_BCE, GOOSEW_BCE: goose and goosew with the --bce-cert patch, for the
#   certificate steps (skipped when unset).
# LLVM20: an LLVM 20 bin directory, for SAW (default Homebrew's llvm@20).
# SAW_HOME: SAW 1.6's directory (default ../tools/saw-1.6 beside this
#   repository), for the proofs; zig on PATH for the x86-64 one.
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
goosew=${GOOSEW:-$root/bin/goosew}
goose=${GOOSE:-goose}
llvm20=${LLVM20:-/opt/homebrew/opt/llvm@20/bin}
saw_home=${SAW_HOME:-$root/../tools/saw-1.6}
bcecheck=$root/.lake/build/bin/bcecheck
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work" || exit 1
pass=0; fail=0; skip=0

ok()   { pass=$((pass + 1)); echo "ok    $1"; }
bad()  { fail=$((fail + 1)); echo "FAIL  $1"; [ -f log ] && sed 's/^/      /' log | tail -15; }
skip() { skip=$((skip + 1)); echo "skip  $1"; }
# check NAME PATTERN COMMAND...: the command succeeds and prints PATTERN.
check() {
  name=$1; pattern=$2; shift 2
  if "$@" > log 2>&1 && { [ -z "$pattern" ] || grep -q -e "$pattern" log; }; then ok "$name"; else bad "$name"; fi
}
# fails NAME PATTERN COMMAND...: the command fails and prints PATTERN.
fails() {
  name=$1; pattern=$2; shift 2
  if ! "$@" > log 2>&1 && grep -q -e "$pattern" log; then ok "$name"; else bad "$name"; fi
}
has() { command -v "$1" > /dev/null 2>&1; }

cp "$here"/*.goose "$here"/host.c "$here"/dlhost.c .
# A C function's symbol: with a leading underscore on Mach-O.
if [ "$(uname)" = Darwin ]; then us=_; dl=; else us=; dl=-ldl; fi
[ -x "$goosew" ] || { echo "no goosew at $goosew (scripts/build-goosew.sh)"; exit 1; }

# 1. Check, run, build.
check "goosew --version" "goose-to-wasm" "$goosew" --version
check "goosew --check" "" "$goosew" --check sumsq.goose
check "--target c --run" "^285$" "$goosew" sumsq.goose --target c -O2 -o sumsq.c --run
check "the C builds alone" "^285$" sh -c 'cc -std=gnu11 -O2 sumsq.c -o sumsq -lm && ./sumsq'
check "release overflow wraps" "^-9223372036854775808$" "$goosew" overflow.goose --target c -O2 -o overflow.c --run
fails "--debug overflow stops" "integer overflow (debug)" "$goosew" overflow.goose --target c -O2 --debug -o overflow-debug.c --run
check "--cache-dir" "" "$goosew" sumsq.goose --cache-dir cache -O2 -o cached.wasm

# 2. A library for a C host.
check "--header and --emit-runtime" "" sh -c "'$goosew' kernel.goose --target c -O2 --header kernel.h -o kernel.c && '$goosew' --emit-runtime runtime.c"
check "header declares sum_sq" "int64_t sum_sq(gs_slice arg0);" cat kernel.h
check "export is an asm label with the platform's prefix" '__asm__(G_ASM_SYM("sum\\137sq"))' grep g_export kernel.c
check "C host, the header as written" "sum_sq = 30" sh -c 'cc -O2 host.c kernel.c runtime.c -o host -lm && ./host'
check "the export's symbol is C's" " T ${us}sum_sq$" sh -c 'cc -O2 -c kernel.c -o kernel.o && nm kernel.o'
check "--shared" " T ${us}sum_sq$" sh -c "'$goosew' kernel.goose --shared -O2 -o libkernel.so && nm libkernel.so"
check "dlsym finds the export" "sum_sq = 30" sh -c "cc dlhost.c -o dlhost $dl && ./dlhost ./libkernel.so"
check "direct externs link" "^two pids$" "$goosew" extern.goose --target c -O2 -o extern.c --run

# 3. Assembly.
check "arm64 or host -S" "^${us}sum_sq:" sh -c 'cc -O2 -S -fno-asynchronous-unwind-tables -fno-unwind-tables kernel.c -o kernel.s && cat kernel.s'
if [ "$(uname -m)" = arm64 ]; then
  check "sum_sq's loop (arm64)" "madd	x" sh -c "awk '/^${us}sum_sq:/,/End function/' kernel.s"
  check "no CFI with both flags" "^0$" sh -c 'grep -c cfi_ kernel.s || true'
fi
check "x86-64 -S" "imulq" sh -c "cc -O2 -S -target x86_64-apple-macos13 -fno-asynchronous-unwind-tables kernel.c -o kernel-x86.s && awk '/^_sum_sq:/,/End function/' kernel-x86.s"
check "objdump one symbol" "<${us}sum_sq>:" sh -c "cc -O2 -c kernel.c -o kernel.o && objdump -d --disassemble-symbols=${us}sum_sq kernel.o"
check "g_fn numbers from --dump-ir" "g_fn2	sum_sq" sh -c "'$goosew' kernel.goose --target c -O2 --dump-ir | jq -r '.tokens as \$t | .nodes[] | select(.kind==3) | \"g_fn\(.id)\t\(\$t[.token].text)\"'"
check "goosew: axpy vectorized" "mla.4s\|pmulld\|vpmulld" sh -c "awk '/^${us}axpy:/,/End function/' kernel.s"
check "goosew: clang's remark" "remark: vectorized loop" sh -c 'cc -O2 -c kernel.c -o /dev/null -Rpass=loop-vectorize'
if has "$goose"; then
  check "upstream: goose -o --header" "gs_i64 sum_sq(sl_i64" sh -c "'$goose' -o up.c kernel.goose --header up.h && cat up.h"
  check "upstream: axpy vectorized" "mla.4s\|pmulld\|vpmulld" sh -c "cc -O2 -S -fno-asynchronous-unwind-tables -fno-unwind-tables up.c -o up.s && awk '/^_axpy:/,/End function/' up.s"
  check "upstream: goose build --dry-run" "-O2" "$goose" build --dry-run -o sumsq-up sumsq.goose
else
  skip "upstream goose (not on PATH)"
fi

# 4. WebAssembly.
check "wasm-direct" "" "$goosew" sumsq.goose -O2 -o sumsq.wasm
if has node; then
  check "node host" "^285$" node "$root/scripts/run-goosew-wasm.mjs" sumsq.wasm
  check "GOOSE_WASM_HOST --run" "^285$" env GOOSE_WASM_HOST="$root/scripts/run-goosew-wasm.mjs" "$goosew" sumsq.goose -O2 -o sumsq.wasm --run
  check "--library export" "^285$" sh -c "'$goosew' wkernel.goose -O2 --library -o wkernel.wasm && node '$root/scripts/run-goosew-wasm.mjs' wkernel.wasm sum_sq_below 10"
else
  skip "node (not on PATH)"
fi
fails "slice exports are C only" "public exports accept numeric and bool values only" "$goosew" kernel.goose -O2 --library -o kernel.wasm
if has wasm-dis; then check "wasm-dis" '(export "_start"' wasm-dis sumsq.wasm; else skip "wasm-dis (binaryen)"; fi

# 5. Certificates.
if [ -x "$bcecheck" ] && [ -n "${GOOSE_BCE:-}" ]; then
  check "goose --bce-cert, bcecheck" "accepted:    2" sh -c "'$GOOSE_BCE' --check --bce-cert up.cert kernel.goose && '$bcecheck' up.cert"
else
  skip "goose --bce-cert (GOOSE_BCE unset or no bcecheck: lake build)"
fi
if [ -x "$bcecheck" ] && [ -n "${GOOSEW_BCE:-}" ]; then
  check "goosew --bce-cert, bcecheck" "accepted:    2" sh -c "'$GOOSEW_BCE' kernel.goose --target c -O2 --header k.h -o k.c --bce-cert w.cert && '$bcecheck' w.cert"
else
  skip "goosew --bce-cert (GOOSEW_BCE unset or no bcecheck: lake build)"
fi

# 5. SAW: goosew's C at LLVM -O0; upstream's x86-64 machine code.
if [ -x "$saw_home/bin/saw" ] && [ -x "$llvm20/clang" ]; then
  cp "$here"/saw/* .
  check "SAW, goosew's g_fn2 (LLVM -O0)" "Proof succeeded! g_fn2" sh -c "'$goosew' kernel.goose --target c -O2 --standalone --header kernel.h -o kernel.c && '$llvm20/clang' -g -O0 -emit-llvm -c kernel.c -o kernel.bc && PATH='$saw_home/bin':\$PATH saw sum_sq_llvm.saw"
  if has zig && has "$goose"; then
    check "SAW, upstream's sum_sq_g (x86-64 machine code)" "All goals succeeded" sh -c "'$goose' -o up.c kernel.goose --standalone --header up.h && zig cc -target x86_64-linux-musl -O2 -fno-vectorize -fno-slp-vectorize -fno-inline-functions -c up.c -o up.o && zig cc -target x86_64-linux-musl -static main.c up.o -o kernel.elf && '$llvm20/clang' -target x86_64-unknown-linux-gnu -ffreestanding -O0 -emit-llvm -c caller.c -o caller.bc && PATH='$saw_home/bin':\$PATH saw sum_sq_x86.saw"
  else
    skip "SAW x86-64 (needs zig and goose)"
  fi
else
  skip "SAW (no $saw_home/bin/saw or $llvm20/clang)"
fi

echo "$pass passed, $fail failed, $skip skipped"
[ "$fail" = 0 ]
