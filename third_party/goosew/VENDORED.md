# goosew, vendored

Commit: dcabf25b785cc72242e1181e41c0067a510a649d (2026-12-11)

goosew is goose-to-wasm's Goose compiler, written in Goose ("self-hosted"),
by mewhhaha: https://github.com/mewhhaha/goose-to-wasm, Apache-2.0 (LICENSE
here; native/runtime/ has its own LICENSE and NOTICE). It compiles Goose to
WebAssembly or to C, independently of upstream goose's C++ compiler, and
compiles under upstream goose itself.

What is here, copied from the commit above by `scripts/vendor-goosew.sh`:
`selfhost/` (the compiler, about 82,000 lines of Goose), `stdlib/` (its
standard library), `native/` (the C runtime headers the compiler embeds in
the C it writes, less their tests) and `LICENSE`. The rest of goose-to-wasm
(benchmark results, the Wasm hosts, the Rust AOT backend, the bootstrap
seed, its tests) is not.

## Our changes

Everything else is upstream's, unchanged, except:

1. `selfhost/main.build`, a sidecar mapping the `"libc.so.6"` library name
   of `driver.goose` to libSystem on macOS, so that a build with upstream
   goose runs there (goose-to-wasm's own macOS release is built from its
   bootstrap seed instead). Not a patch for upstream.
2. The patches in `patches/`, applied on top by the vendor script in name
   order (`git format-patch` files made on goose-to-wasm at the commit
   above; their `tests/` parts are left out, the tests not being
   vendored):

   | Patch | Files it changes here | What |
   |---|---|---|
   | `0001-goosew-vectorize.patch` | `native/storage.h`, `selfhost/codegen_c.goose`, `selfhost/codegen_c_storage.goose` | An indexed element's address is also a C pointer and plain values are loaded and stored through it, and the load and store helpers copy with `__builtin_memcpy`, so clang vectorizes loops over slices and arrays (docs/goosew.md 3.4). To be offered upstream (not sent as of 2026-12-11). The same file as `~/Dev/Goose/patches/goosew-vectorize.patch`, described in `goosew-vectorize.md` beside it. |

   A patch that has landed upstream is deleted here at the refresh that
   brings it in; one that no longer applies stops the script.

Not applied: `~/Dev/Goose/patches/goosew-bce-cert.patch` (the `--bce-cert`
certificates of docs/goosew-certificates.md). It was made on 63e69002, the
commit vendored until 2026-12-11, and needs a rebase to apply to this one.

## Building

`scripts/build-goosew.sh`: upstream goose v2026.5 builds it in about 5 to 6
minutes (-O2) into `bin/goosew`, with `bin/stdlib` beside it.

Refresh with `scripts/vendor-goosew.sh [CLONE [COMMIT]]` and commit the
result, naming the commit.

## History

- 63e69002 (2026-12-06): first vendored, unchanged. Its exports and direct
  externs did not link on macOS (docs/goosew.md 2.3).
- dcabf25 (2026-12-11): upstream's v2026.6-2, with its own fix for the
  macOS symbols (45af807); `0001-goosew-vectorize.patch` added.
