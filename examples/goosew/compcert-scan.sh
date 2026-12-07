#!/bin/sh
# What CompCert's C parser would be handed for a generated C file, without
# CompCert: preprocess it as CompCert 3.18 configured for aarch64-macos does
# (configure's cprepro_options, driver/Frontend.ml's predefined macros), keep
# only the lines that come from the file itself (not the system headers),
# and count the constructs that CompCert rejects or that fall outside its
# verified part.
#
#   examples/goosew/compcert-scan.sh prog.c [more cc flags...]
#
# TARGET_* are predefined because macOS's TargetConditionals.h stops with
# "unknown compiler" once __GNUC__ and __clang__ are undefined. This is an
# approximation: CompCert's own stddef.h and stdarg.h are not used, so
# __builtin_offsetof and __builtin_va_* show up (CompCert accepts both).
set -eu
src=${1:?usage: compcert-scan.sh prog.c [cc flags...]}
shift
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cc -arch arm64 -U__GNUC__ -U__clang__ -U__BLOCKS__ '-D__attribute__(x)=' '-D__asm(x)=' \
  '-D_Nullable=' '-D_Nonnull=' '-D__DARWIN_OS_INLINE=static inline' -Wno-#warnings \
  -Wno-builtin-macro-redefined -E \
  -D__COMPCERT__ -D__COMPCERT_MAJOR__=3 -D__COMPCERT_MINOR__=18 -D__COMPCERT_VERSION__=318 \
  -U__STDC_IEC_559_COMPLEX__ -D__STDC_NO_ATOMICS__ -D__STDC_NO_COMPLEX__ \
  -D__STDC_NO_THREADS__ -D__STDC_NO_VLA__ \
  -DTARGET_CPU_ARM64=1 -DTARGET_OS_MAC=1 -DTARGET_OS_OSX=1 "$@" "$src" -o "$out/all.i"
base=$(basename "$src")
awk -v f="$base" '
  /^# [0-9]+ "/ { split($0, q, "\""); n = split(q[2], p, "/"); own = (p[n] == f); next }
  own && NF { print }' "$out/all.i" > "$out/own.c"
echo "$src: $(wc -l < "$out/own.c" | tr -d ' ') lines of its own after preprocessing"
for pat in '__int128' '__asm__' '__thread' '_Thread_local' '__atomic_[a-z_]*' '_Atomic' \
           '__builtin_[a-z_0-9]*' '#pragma pack' '= *{}'; do
  grep -o -- "$pat" "$out/own.c" | sort | uniq -c | sed 's/^/  /'
done
