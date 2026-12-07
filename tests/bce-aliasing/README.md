# Bounds checks and aliasing references

A test of an open question from [docs/references.md](../../docs/references.md):
goose's bounds-check pass treats references in distinct parameter root
classes as distinct storage (`src/bce.h:76-78`, `:457`), and
[docs/noalias.md](../../docs/noalias.md) case 3 shows two exact classes that
view one global. Could a check then be removed that a shrink through the
other reference makes fail?

Each program establishes a bound (`b.len > 3`, `i < a.len`), changes the
storage behind it through a second reference that aliases the first, then
indexes. A sound pass keeps the check, and the release build traps as the
debug build does:

| Program | Shape | goose v2026.5 and master (307aa515) |
|---|---|---|
| `grow.goose` | two classes naming one global array, shrunk through one | check kept, traps |
| `ints.goose` | two classes naming one global integer, written through one | check kept, traps |
| `nested.goose` | a nested function passes its parameter beside the enclosing function's variable | check kept, traps |
| `rec.goose` | a recursive call passes one array as both parameters | refused at compile time (§7.8) |
| `recint.goose` | the same with integer references | check kept, traps |
| `control_write.goose` | two distinct arrays, an element written through one | check removed (correctly) |
| `control_resize.goose` | two distinct arrays, one shrunk | check kept |

So no unsound removal, and the controls show why: the pass removes `b[3]`'s
check across an element write through the other reference, but not across
a possible shrink through any reference, distinct class or not. The
distinct-classes assumption is not relied on for lengths that a shrink could
lower.

```sh
tests/bce-aliasing/run.sh                                  # goose on PATH
GOOSE=... CERT_GOOSE=<goose with --bce-cert> tests/bce-aliasing/run.sh
```

`CERT_GOOSE` adds each program's certificate summary (how many checks were
removed). Run on macOS arm64.
