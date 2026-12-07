#!/bin/sh
# Runs the aliasing tests: each program must trap at its marked index in a
# release build, as it does in a debug one. With CERT_GOOSE set to a goose
# built with the --bce-cert patch, also says whether the marked check was
# removed.
#
#   tests/bce-aliasing/run.sh                 # goose on PATH
#   GOOSE=... CERT_GOOSE=... tests/bce-aliasing/run.sh
set -u
here=$(cd "$(dirname "$0")" && pwd)
goose=${GOOSE:-goose}
out=$(mktemp -d)
fail=0
for f in grow ints nested rec recint control_write control_resize; do
    src=$here/$f.goose
    if ! "$goose" build -o "$out/$f" "$src" > "$out/$f.log" 2>&1; then
        printf '%-15s refused at compile time: %s\n' "$f" "$(grep -m1 error "$out/$f.log")"
        continue
    fi
    res=$("$out/$f" 2>&1 | tail -1)
    case $f in
        control_*) want=ok ;;
        *) want=trap ;;
    esac
    case $res in
        *"out of bounds"*) got=trap ;;
        *) got=ok ;;
    esac
    [ "$got" = "$want" ] || fail=1
    printf '%-15s %-5s (want %s): %s\n' "$f" "$got" "$want" "$res"
    if [ -n "${CERT_GOOSE:-}" ]; then
        "$CERT_GOOSE" --check --bce-cert "$out/$f.cert" "$src" > /dev/null 2>&1
        printf '%-15s   %s\n' "" "$(tail -1 "$out/$f.cert")"
    fi
done
rm -rf "$out"
exit $fail
