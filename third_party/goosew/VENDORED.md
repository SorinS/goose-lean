# goosew, vendored

Commit: 63e69002ea8fbe8b76b0060d25275209831e9b75 (2026-12-06)

goosew is goose-to-wasm's Goose compiler, written in Goose ("self-hosted"),
by mewhhaha: https://github.com/mewhhaha/goose-to-wasm, Apache-2.0 (LICENSE
here; native/runtime/ has its own LICENSE and NOTICE). It compiles Goose to
WebAssembly or to C, independently of upstream goose's C++ compiler, and
compiles under upstream goose itself.

What is here, copied unchanged from the commit above by
`scripts/vendor-goosew.sh`: `selfhost/` (the compiler, about 76,000 lines of
Goose), `stdlib/` (its standard library), `native/` (the C runtime headers
the compiler embeds in the C it writes, less their tests) and `LICENSE`. The
rest of goose-to-wasm (benchmark results, the Wasm hosts, the Rust AOT
backend, the bootstrap seed) is not.

Our one addition is `selfhost/main.build`, a sidecar mapping the
`"libc.so.6"` library name of `driver.goose` to libSystem on macOS, so that
a build with upstream goose runs there (goose-to-wasm's own macOS release is
built from its bootstrap seed instead).

Build it with `scripts/build-goosew.sh`: upstream goose v2026.5 builds it in
about 1.5 to 2.5 minutes (-O2) into `bin/goosew`, with `bin/stdlib` beside it. Built
that way on macOS arm64 from 63e69002, it writes byte-for-byte the C that
goose-to-wasm's v2026.5-2 release does for the same program.

Refresh with `scripts/vendor-goosew.sh [CLONE [COMMIT]]` and commit the
result, naming the commit.
