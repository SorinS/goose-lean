# goosew: from Goose to assembly, and how much of it is verified

goosew is goose-to-wasm's Goose compiler, vendored in `third_party/goosew`
(see its VENDORED.md). This note is a how-to for using it to get machine
code from Goose, through C and through WebAssembly, and an account of what
of that chain is proved, checked per build, or trusted today, with a
recommended path to "verified assembly".

Everything below was run on macOS arm64 (Darwin 25.6, Apple clang 21.0.0),
first on 2026-12-07 and again on 2026-12-11 with goosew v2026.6-2 (vendored
commit dcabf25 plus our vectorization patch, `third_party/goosew/patches`)
built by upstream goose v2026.5; the proofs also used Homebrew LLVM 20.1.8 (for
bitcode), zig 0.16 (clang 21.1.8, for an x86-64 Linux build), SAW 1.6,
Node 26.9 and binaryen 132. The outputs quoted are what the commands printed,
trimmed. `examples/goosew/check.sh` runs the commands again on the files in
`examples/goosew/` and checks what they print (36 checks; steps whose tools
are missing are skipped):

```sh
examples/goosew/check.sh
# with the certificate steps:
GOOSE_BCE=~/Dev/Goose/goose-bce.git/build/goose GOOSEW_BCE=/path/to/patched/goosew \
  examples/goosew/check.sh
```

The two native routes documented here:

```
Goose ──goosew --target c──► C ──clang (or another C compiler)──► assembly, object, executable
Goose ──goosew (wasm-direct)──► .wasm ──a Wasm engine──► machine code
```

goosew's third route, `--target aot-x64|aot-aarch64` through the Rust
`wtime-aot` backend, is left out on purpose.

## 1. Building and running goosew

### 1.1 Build

```sh
scripts/build-goosew.sh          # bin/goosew, and bin/stdlib -> third_party/goosew/stdlib
bin/goosew --version
```

```
goose-to-wasm v2026.6-2 (Goose v2026.6)
```

The build is `goose build -O2 -o bin/goosew third_party/goosew/selfhost/main.goose`;
it took 5 min 44 s here and prints about 1,250 warnings (`redundant 'as i64'`
and the like), which are upstream goose's opinion of goosew's source and
harmless. (goosew is written for Goose v2026.6 and still builds under
v2026.5.) goosew finds its standard library in a `stdlib` directory beside
the executable (the symlink the script makes), else in `GOOSE_STDLIB`;
`--stdlib DIR` overrides both. A goosew built elsewhere needs a `stdlib`
beside it or `--stdlib`.

`bin/goosew guide --list` lists the built-in language and CLI notes
(`rules`, `types`, `structs`, `refs`, `control`, `stdlib`, `cli`, `idioms`);
`bin/goosew guide cli` is the CLI one. `bin/goosew --help` lists the flags;
a few that exist are not in it: `--cc`, `--library`, `--dump-ir`.

### 1.2 Check

```sh
bin/goosew --check prog.goose
bin/goosew --check --error-format json prog.goose
```

```
bad.goose:3:20: error: operator does not accept these operand types: `i32` and `const u8[:]`
   3 |     let y: i64 = x + "a";
     |                    ^
```

Exit status 1 on errors. `--check` runs the checker and the lifetime
analysis without generating code; on goosew's own 82,000 lines it takes
1.3 s.

### 1.3 Run and build

The default target is direct WebAssembly (section 4). For native code:

```sh
bin/goosew examples/goosew/sumsq.goose --target c -O2 -o sumsq.c --run
```

```
285
```

With `--target c` (or `--target native`, the same), `-o` names the **C
file**: `-o sumsq.c --run` writes `sumsq.c`, compiles it to `sumsq.c.bin`
and runs that. (`-o sumsq --run` writes C into a file called `sumsq` and
the executable to `sumsq.bin`.) Without `--run` goosew only writes C; it
has no "build an executable" mode of its own. The command `--run` uses is
`cc -std=gnu11 -O2 -x c sumsq.c -x none -lm -lpthread` on macOS (`-lm -ldl
-pthread` on Linux; the C compiler is `--cc`, else `CC`, else `cc`), and
the emitted C builds on its own just as well:

```sh
cc -std=gnu11 -O2 sumsq.c -o sumsq -lm && ./sumsq
```

### 1.4 Flags that matter

| Flag | What it does (as observed) |
|---|---|
| `-O0`, `-O1`, `-O2` (default) | goosew's own optimizer: inlining, and its bounds-check removal, which runs at `-O2` only. For `examples/goosew/kernel.goose`, `-O0` and `-O1` keep both index checks of `axpy`, `-O2` removes both. It does not change the C compiler's level. |
| `--debug` | Checked arithmetic and conversions: `x += 1` on `i64::MAX` wraps to `-9223372036854775808` without it and stops with `goose runtime error: integer overflow (debug): 9223372036854775807 + 1 at i64 (overflow.goose:3)` with it. It adds no `#line` directives. |
| `--check` | Check only (above). |
| `--stdlib DIR` | The standard library (above). |
| `--jobs N\|auto`, `-j N` | Worker threads. Compiling goosew's own source to C (44 MB of C) took 1.57 s with `-j 1` and 1.56 s with `-j auto` on 8 cores (this build, by upstream goose, gains nothing from the workers; a goosew built from its own C takes 0.9 s). |
| `--cache-dir DIR` | A content-addressed cache of checked and generated output. The same self-compile: 1.88 s cold, 0.24 s warm. The cache is off with `--shared`, `--header`, `--emit-runtime` and `--run` to C. |
| `--error-format json` | Diagnostics as JSON. |
| `--cc PATH` | The C compiler for `--run` and `--shared`. |
| `--dump-ir` | The checked program as JSON (tokens, nodes, types, symbols); used in 3.2 to name functions. |
| `--library` | A Wasm module without `main` (section 4). |

## 2. Emitting C

### 2.1 A whole program

`bin/goosew sumsq.goose --target c -O2 -o sumsq.c` writes one file
(6,140 lines for the 11-line `sumsq.goose`) that compiles alone. In order:

- A comment and macros describing how the same file builds as one unit
  (the default: everything `static`) or as several (`G_RUNTIME_UNIT`,
  `G_UNITS=n`/`G_UNIT=k`: the program's functions dealt out over units by
  `G_IN_UNIT(slice)` guards, for parallel C compilation of large programs).
- The runtime, about 5,900 lines: upstream goose's plain-C runtime
  (`third_party/goosew/native/runtime/`, unmodified from aardappel/goose
  2e2bedef, Apache-2.0) and goosew's own native headers (threads, pools,
  storage, images). It includes the platform's headers (`stdio.h`,
  `pthread.h`, `dlfcn.h`, `mach-o/dyld.h` on macOS, ...).
- The program: per-type typedefs `g_t<N>` (`typedef int64_t g_t5;`,
  `typedef GSlice g_t13;`), load and store helpers, then each function as
  `g_fn<N>`, where `N` is the function's node number in goosew's IR, and
  `main` at the end. Locals are `g_s<N>` (source variables) and `g_v<N>`
  (temporaries). No Goose name appears in the C.

`sum_sq` from `sumsq.goose`, as `g_fn2` (`-O2`, so no bounds check: the
loop is over the slice itself):

```c
G_L2 g_t5 g_fn2(int64_t g_base,g_t13 g_s2) {
...
GRef g_v3=g_ref(&g_s2);
...
for(;;) {
GRef g_v6=g_ref(&g_s2);
g_v5=g_len(g_v6,5,-1,0);
if(g_v4>=g_v5)break;
unsigned char *g_m7=g_element_unchecked_mem(g_address(g_v6),5,-1,0,8,g_v4);
GRef g_v7=g_ref(g_m7);
g_t5 g_v8=g_load_at_5(g_m7);
...
g_t5 g_v12=(g_t5)((uint64_t)g_v10*(uint64_t)g_v11);
g_t5 g_v13=(g_t5)((uint64_t)g_v9+(uint64_t)g_v12);
```

Three things about this C matter later:

- A reference is `typedef uintptr_t GRef`: addresses are integers, and
  loads and stores are bytewise copies (`memcpy`, as `__builtin_memcpy`).
  An indexed element is the exception since our patch: its address is
  also a C pointer, `unsigned char *g_m<N>`, computed from the array's
  base in pointer arithmetic, and plain values are loaded and stored
  through it (`g_load_at_<T>`, `g_store_at_<T>`); the `GRef` beside it
  (`g_v7` above) serves whatever takes a reference. Unpatched goosew
  computes `base + i*width` in integers and converts back at each access,
  which is what kept clang from vectorizing its loops (3.4).
- A slice is `struct { GRef base; int64_t len; }`, passed and returned by
  value.
- Exported functions (below) and recursive ones start with
  `g_stack_check()`, which compares the address of a local, as an
  integer, with the stack's lower bound
  (`(uintptr_t)&here - g_native_stack_low < 131072`). Other functions do
  not (63e69002 put it in every function).

### 2.2 A library for a C host

```sh
bin/goosew kernel.goose --target c -O2 --header kernel.h -o kernel.c
bin/goosew --emit-runtime runtime.c
cc -O2 host.c kernel.c runtime.c -o host -lm && ./host
```

```
sum_sq = 30
axpy   = 11 21 31 41
```

- `--header FILE` writes the host's header and makes the C a library: no
  `main`, entry points `goose_init(argc, argv)` and `goose_exit()`, and the
  `export fn`s. It also leaves the runtime out of the C
  (`GS_SEPARATE_RUNTIME`): link the runtime unit that `--emit-runtime`
  writes, as above.
- `--standalone` with `--header` keeps the runtime in the C instead.
- `--shared` with an `-o` that does not end in `.c` links a shared library
  itself (`cc -std=gnu11 -O2 -shared -fPIC ...`, with
  `-install_name @rpath/NAME` on macOS); with `-o x.c` it writes the C
  (with `__declspec(dllexport)` lines for Windows). `--header` and
  `--shared` imply `--target c`.

The header (`examples/goosew/kernel.goose`):

```c
#pragma once
#include <stdint.h>
typedef struct { void *data; int64_t len; } gs_slice;
#ifdef __cplusplus
extern "C" {
#endif
void goose_init(int argc, char **argv);
void goose_exit(void);
int64_t sum_sq(gs_slice arg0);
void axpy(gs_slice arg0, int32_t arg1, gs_slice arg2);
#ifdef __cplusplus
}
#endif
```

A `--shared` library's exports are found by name
(`examples/goosew/dlhost.c`):

```sh
bin/goosew kernel.goose --shared -O2 -o libkernel.so
cc dlhost.c -o dlhost && ./dlhost ./libkernel.so          # sum_sq = 30
```

### 2.3 How an `export fn` reaches the C, and its symbol

The syntax is `export fn name(...)`, or `export "symbol" fn name(...)` to
give the symbol. goosew compiles the function as an ordinary `g_fn<N>` and
adds a wrapper, `g_export<N>`, whose **assembler name** is the export's
name, given with a GNU asm label (the string octal-escaped where a
character is not a letter or a digit) behind the platform's symbol prefix:

```c
int64_t g_export2(GForeignSlice g_s2) __asm__(G_ASM_SYM("sum\137sq"));   /* "sum_sq" */
int64_t g_export2(GForeignSlice g_s2){
if(g_in_goose)g_panic("exported function called while Goose code is running on this thread (§7.11)");
if(!g_initialized)gs_panic("goose_init must be called before exported functions");
g_in_goose=1;
int64_t g_export_ret=g_fn2(NULL,g_global_regions,(GSlice){g_ref(g_s2.data),g_s2.len});g_in_goose=0;return g_export_ret;}
```

So `grep sum_sq kernel.c` finds nothing: the definition is `g_export2`, and
the name is only in the string. `G_ASM_SYM` prepends
`__USER_LABEL_PREFIX__`, the prefix the C compiler gives every C name:
nothing on Linux (ELF), an underscore on macOS (Mach-O). The symbol in the
object is therefore the one a C caller of the header's `sum_sq` references:

```
$ nm kernel.o | grep sum_sq
0000000000000000 T _sum_sq
0000000000000710 t _sum_sq.cold.1
000000000000071c t _sum_sq.cold.2
```

and the header links as written, on both. Direct C externs
(`extern fn getpid() -> i32;`, no library string) are declared the same
way, `extern g_t4 g_ext_2(void) __asm__(G_ASM_SYM("getpid"));`
(`examples/goosew/extern.goose`); externs with a library string go through
`dlsym`.

Until 45af807 (2026-12-07) the label was the bare name. On macOS the
object then defined `sum_sq` where C wants `_sum_sq`: the header did not
link (`Undefined symbols: "_sum_sq"`), `dlsym(h, "sum_sq")` on a
`--shared` library returned NULL, and direct externs failed to link
(`"getpid", referenced from: _main`). goose-to-wasm fixed it the day
after this note was first written; the workaround `examples/goosew/host.c`
carried is gone.

Upstream goose, for comparison, names the wrapper in C:
`gs_i64 sum_sq(sl_i64 gs_export_arg0)` calls `static gs_i64 sum_sq_g(void *p0_data, int64_t p0_len)`.

## 3. Assembly

### 3.1 From the C

```sh
cc -O2 -S -fno-asynchronous-unwind-tables -fno-unwind-tables kernel.c -o kernel.s   # arm64
cc -O0 -S kernel.c -o kernel-O0.s
cc -O2 -S -target x86_64-apple-macos13 -fno-asynchronous-unwind-tables kernel.c -o kernel-x86.s
cc -O2 -c kernel.c -o kernel.o
objdump -d --disassemble-symbols=_sum_sq kernel.o     # sum_sq on Linux
otool -tV -p _sum_sq kernel.o
```

On Darwin arm64, `-fno-asynchronous-unwind-tables` alone leaves the `.cfi_`
directives in (64 lines of them in `kernel.s`); with `-fno-unwind-tables`
as well they are gone. On x86-64 the first flag is enough. Cross targets
need only the target's headers: `-target x86_64-apple-macos13` works with
the macOS SDK; an x86-64 Linux target needs a sysroot (section 5.3 (c) uses
`zig cc -target x86_64-linux-musl`, which brings its own).

### 3.2 Finding one function

- **Export it.** The export's symbol (`_sum_sq` above) is the easiest
  handle. At clang `-O2` the static `g_fn<N>` it calls is inlined into it,
  so the export's code is the function's code plus the wrapper.
- **By `g_fn<N>`.** `--dump-ir` gives the node numbers:

  ```sh
  bin/goosew kernel.goose --target c -O2 --dump-ir |
    jq -r '.tokens as $t | .nodes[] | select(.kind==3) | "g_fn\(.id)\t\($t[.token].text)"'
  ```

  ```
  g_fn2	sum_sq
  g_fn25	axpy
  ```

  Generic functions appear once per specialization (two `g_fn<N> twice`
  lines for `twice(21)` and `twice(1.5)`; `.origin` is the generic). The
  numbers are those of the same compile; standard library functions are in
  the list too.
- **Keep it out of line.** The C has no `noinline` to add without editing
  it, but `clang -O0` keeps every `g_fn<N>` (`_g_fn2:` in `kernel-O0.s`),
  and `-O2 -fno-inline-functions` keeps the program's functions while
  still inlining the runtime's `always_inline` helpers. Expect LLVM to
  change the signature of a static function: in an x86-64 `-O2
  -fno-inline-functions` build of 63e69002's C `g_fn2` lost its unused
  `env` and `base` arguments and took the slice in `rdi`, `rsi`.

### 3.3 `sum_sq` on arm64, annotated

`cc -O2 -S -fno-asynchronous-unwind-tables -fno-unwind-tables kernel.c`,
the export `sum_sq` (`g_fn2` inlined):

```asm
_sum_sq:                                ; @"\01_sum_sq"   the asm label
	sub	sp, sp, #32
	stp	x29, x30, [sp, #16]
	add	x29, sp, #16
	adrp	x9, _g_in_goose@PAGE            ; wrapper: re-entry check
	ldrb	w8, [x9, _g_in_goose@PAGEOFF]
	cmp	w8, #1
	b.eq	LBB0_14                         ;   -> g_panic
	adrp	x8, _g_initialized@PAGE         ; wrapper: goose_init called?
	ldrb	w8, [x8, _g_initialized@PAGEOFF]
	tbz	w8, #0, LBB0_15                 ;   -> gs_panic
	mov	w8, #1
	strb	w8, [x9, _g_in_goose@PAGEOFF]   ; g_in_goose = 1
	adrp	x8, _g_native_stack_low@PAGE    ; g_stack_check():
	ldr	x8, [x8, _g_native_stack_low@PAGEOFF]
	sub	x10, x29, #1                    ;   (fp - 1) - stack_low
	sub	x8, x10, x8
	lsr	x8, x8, #17                     ;   < 128 KiB ?
	cbz	x8, LBB0_13                     ;   -> "native call stack overflow"
	cmp	x1, #1                          ; x0 = a.data, x1 = a.len
	b.lt	LBB0_6                          ; empty: return 0
	cmp	x1, #4
	b.hs	LBB0_7
	...
LBB0_7:                                 ; four accumulators
	and	x10, x1, #0x7ffffffffffffffc    ; len rounded down to 4
	add	x14, x0, #16
	mov	x15, x10
LBB0_8:                                 ; main loop, 4 elements a round
	ldp	x16, x17, [x14, #-16]
	ldp	x2, x3, [x14], #32
	madd	x8, x16, x16, x8                ; s0 += x*x
	madd	x11, x17, x17, x11
	madd	x12, x2, x2, x12
	madd	x13, x3, x3, x13
	subs	x15, x15, #4
	b.ne	LBB0_8
	add	x8, x11, x8                     ; s = s0 + s1 + s2 + s3
	add	x11, x13, x12
	add	x8, x11, x8
	cmp	x1, x10
	b.eq	LBB0_12
LBB0_10:
	sub	x11, x1, x10
	add	x10, x0, x10, lsl #3
LBB0_11:                                ; the remaining 0 to 3 elements
	ldr	x12, [x10], #8
	madd	x8, x12, x12, x8
	subs	x11, x11, #1
	b.ne	LBB0_11
LBB0_12:
	strb	wzr, [x9, _g_in_goose@PAGEOFF]  ; g_in_goose = 0
	mov	x0, x8
	ldp	x29, x30, [sp, #16]
	add	sp, sp, #32
	ret
```

No bounds check (none was needed: `for x in a`), wrapping arithmetic as
Goose's release build defines it, and no NEON: AArch64 NEON has no 64-bit
lane multiply, so clang unrolls by four instead. At `-O0` the export calls
`_g_fn2`, which is its own function there. For x86-64 (`-target x86_64-apple-macos13`) the
same loop is four `imulq`/`addq` pairs per round, also not vectorized.

### 3.4 Vectorization: `axpy`, before and after our patch

`axpy` (`dst[i] += k * src[i]` after `if dst.len != src.len { return; }`)
loses both bounds checks at goosew `-O2`. From the vendored goosew
(with `third_party/goosew/patches/0001-goosew-vectorize.patch`) clang
vectorizes it, with a run-time overlap check in front, as it does upstream
goose's C for the same function:

```
$ cc -O2 -c kernel.c -o /dev/null -Rpass=loop-vectorize
kernel.c:2405:8: remark: interleaved loop (interleaved count: 4)            sum_sq: no 64-bit lane multiply
kernel.c:2456:1: remark: vectorized loop (vectorization width: 4, interleaved count: 4)
```

```asm
LBB1_15:                                ; _axpy, 16 elements a round
	ldp	q1, q2, [x10, #-32]
	ldp	q3, q4, [x10]
	ldp	q5, q6, [x11, #-32]
	ldp	q7, q16, [x11], #64
	mla.4s	v1, v5, v0[0]                   ; dst += k * src, four lanes
	mla.4s	v2, v6, v0[0]
	mla.4s	v3, v7, v0[0]
	mla.4s	v4, v16, v0[0]
	stp	q1, q2, [x10, #-32]
	stp	q3, q4, [x10], #64
	subs	x12, x12, #16
	b.ne	LBB1_15
```

The C it comes from:

```c
unsigned char *g_m8=g_ptr(g_s3.base)+(uint64_t)g_v7*(uint64_t)4;
GRef g_v8=g_ref(g_m8);
g_t4 g_v9=g_load_at_4(g_m8);
...
g_store_at_4(g_m8,g_v15);
```

Unpatched goose-to-wasm (dcabf25, and 63e69002 before it) writes
`GRef g_v8=g_s3.base+(uintptr_t)((uint64_t)g_v7*(uint64_t)4);` and loads
through `g_load_nn_4(g_v8)`, and clang leaves the loop at one
`madd w9, w10, w2, w9` per element:

```
remark: loop not vectorized: call instruction cannot be vectorized
remark: loop not vectorized: instruction cannot be vectorized
```

Two causes, either enough on its own (`~/Dev/Goose/patches/goosew-vectorize.md`
has the IR):

- The element's address is an integer sum converted to a pointer at each
  access (`inttoptr` of a value that changes per iteration). LLVM's scalar
  evolution does not see consecutive accesses off one base: loads are
  costed as gathers ("the cost-model indicates that vectorization is not
  beneficial"), stores cannot be analysed.
- The store is `memcpy(g_ptr(p),&v,sizeof v)`, and macOS's `memcpy` is a
  macro for `__builtin___memcpy_chk`: to an address of unknown extent it
  is still a call to `__memcpy_chk` when the loop vectorizer runs.

Measured on eight kernels (`examples/goosew/bench/run.sh`, also with
`up` for upstream goose or another goosew's path; ns per element, Apple
M1, clang -O2; the same results from all three compilers):

| Kernel | goosew dcabf25 | goosew, patched | upstream goose v2026.5 |
|---|---|---|---|
| `sum_sq32` (i32, by index) | 0.315 | 0.053 | 0.053 |
| `axpy` (i32) | 0.326 | 0.085 | 0.084 |
| `to_lower` (bytes, 1:1) | 0.548 | 0.020 | 0.021 |
| `matvec` (i32) | 0.315 | 0.059 | 0.059 |
| `checksum` (bytes into u32) | 0.114 | 0.010 | 0.010 |
| `sum_sq` (i64) | 0.315 | 0.315 | 0.315 |
| `hex_encode` (bytes, 1:2) | 1.136 | 1.137 | 1.137 |
| `adler32` | 0.408 | 0.409 | 0.408 |

The last three are not vectorized from either compiler's C (no 64-bit
lane multiply on NEON; bounds checks left in the loop; a recurrence that
is not a reduction). Still scalar from goosew's C only: a loop that stores
into a resizable array reached through a reference, or into a local one
after a `push`: the data pointer is reloaded after each bytewise store.

### 3.5 The same through upstream goose

Upstream goose (Homebrew `goose`, v2026.5) writes C with `-o`:

```sh
goose -o kernel.c kernel.goose --header kernel.h     # C for a host; runtime separate
goose --emit-runtime runtime.c
goose -o kernel.c kernel.goose --standalone          # the runtime inside
goose help c                                         # all of the C-writing options
```

`goose build` keeps the C it compiles under `GOOSE_HOME`, and
`--dry-run` prints the commands:

```
$ goose build --dry-run -o sumsq sumsq.goose
/usr/bin/cc -O2 -c ~/.goose/build/runtime/e5a0f153665a/clang-21.0.0-a920ca84-release/goose_runtime.c -o .../goose_runtime.o
/usr/bin/cc -O2 -Wl,-stack_size,0x4000000 ~/.goose/build/prog/sumsq-7f27b4a2/sumsq.c .../goose_runtime.o -o sumsq -lm -pthread
```

(`~/.goose/build/prog/sumsq-7f27b4a2/sumsq.c` is there after a real
build.) Upstream's C names functions `<name>_g` (`sum_sq_g`), splits a
slice parameter into a pointer and a length, keeps Goose's names for
locals (`s_g`, `x_g`), and is shorter: for `kernel.goose` with
`--header`, 601 lines of its own after preprocessing against goosew's
1,154 (`examples/goosew/compcert-scan.sh` counts them). From there the assembly
commands of 3.1 apply unchanged.

## 4. WebAssembly

```sh
bin/goosew sumsq.goose -O2 -o sumsq.wasm                  # the default target, wasm-direct
bin/goosew wkernel.goose -O2 --library -o wkernel.wasm    # no main: exports only
```

`sumsq.wasm` is 1,616 bytes. Its imports are the host functions every
program may use, in a module called `goose`; the os library adds imports
from `env` (`gs_os_read_file` and so on):

```
(import "goose" "write" (func $fimport$0 (param i32 i32)))
(import "goose" "print_i64" (func $fimport$1 (param i64)))
...
(import "goose" "abort" (func $fimport$7 (param i32 i32 i32)))   ;; message, length, source line
(import "goose" "exit" (func $fimport$8 (param i32)))
(export "memory" (memory $0))
(export "_start" (func $2))
```

A Wasm export takes and returns numbers and bools only; `kernel.goose`'s
slice exports are refused (`wasm: public exports accept numeric and bool
values only`), hence `wkernel.goose`'s `sum_sq_below(n: i64)`.

**Inspecting.** What is installed here is binaryen 132 (Homebrew), not wabt:

- `wasm-dis prog.wasm` prints the text format (the listing above).
- `wasm-opt -all prog.wasm --metrics` counts functions and instructions;
  without `-all` it refuses the module (`memory.fill operations require
  bulk memory`).
- `llvm-objdump -d prog.wasm` from Homebrew's LLVM disassembles with
  offsets.
- The `wasm2c` on PATH is binaryen's, and it wrote only wasm2c's 758-line
  prelude, with no functions, both for goosew's module and for a
  one-function module made with `wasm-as`: it does not translate here.
  wabt's `wasm2c` (the usual one, which writes C for the module's
  functions) is not installed.

**Running.** goosew's `--run` looks for goose-to-wasm's Rust hosts or its
`scripts/run_wasm.mjs`, none of which is vendored, so it stops with `no
Wasm runner found`. `scripts/run-goosew-wasm.mjs` is a small Node host for
the `goose` imports (Node 26 here):

```sh
node scripts/run-goosew-wasm.mjs sumsq.wasm                       # 285
node scripts/run-goosew-wasm.mjs wkernel.wasm sum_sq_below 10     # 285
GOOSE_WASM_HOST=scripts/run-goosew-wasm.mjs bin/goosew sumsq.goose -O2 -o sumsq.wasm --run
```

An out-of-bounds index prints `goose runtime error: array index out of
bounds (line 12)` and exits 1. Programs that import from `env` (os, files)
fail to instantiate with it.

**Machine code from the Wasm route.** V8 prints what it compiles:

```sh
node --no-liftoff --print-wasm-code scripts/run-goosew-wasm.mjs wkernel.wasm sum_sq_below 10
```

```
index: 9
kind: wasm function
compiler: TurboFan
0x...a08    28  9b040c83       madd x3, x4, x4, x3      ; s += i*i
0x...a0c    2c  91000484       add x4, x4, #0x1 (1)
0x...a10    30  eb04001f       cmp x0, x4
...
0x...a40    60  38531345       ldurb w5, [x26, #-207]   ; V8's interrupt check
0x...a44    64  35000225       cbnz w5, #+0x44
```

(function index 9: the nine imports come first). That is a JIT's output,
useful for looking, not a build product.

## 5. "Ideally formally verified": the chain, stage by stage

| Stage | goosew | upstream goose | Status today |
|---|---|---|---|
| The language | λG and λG with a store (goose-lean) | same | **proved**, as a model (5.1) |
| Front end, optimizer: Goose → C | goosew's checker and optimizer | goose's | **trusted**, except bounds-check removals: **checked per build** by `bcecheck` (5.2) |
| Runtime (C) | upstream's runtime plus goosew's native headers | upstream's runtime | **trusted** |
| C → LLVM IR → assembly | clang | clang | **trusted** (5.3) |
| Assembler, linker, libc | system | system | **trusted** |
| Wasm route: Goose → Wasm | goosew's Wasm backend | none | **trusted** |
| Wasm → machine code | an engine (V8, wasmtime, ...) | | **trusted** |

### 5.1 What goose-lean proves, and about what

goose-lean's theorems are about λG, a refinement calculus for a core of
Goose, and λG with a store (docs/references.md section 3):

- **Type soundness**: a well-typed program does not go wrong under the
  checked semantics (`soundness`, `soundness_ref`): no failed bounds check,
  no signed overflow.
- **Erasure**: for a well-typed program the erased semantics (checks
  removed) gives the same run as the checked one (`erasure_ref`,
  `release_eq_debug_ref`): removing the checks is safe for well-typed
  programs.
- **Bounds-check certificates**: `Check.sound`, the checker that judges a
  compiler's removals is sound (5.2).
- **noalias**: which slice parameters may be `restrict` in the C, and that
  C11's `restrict` contract holds for them in real runs (docs/noalias.md).

None of this is about goosew or goose: no theorem says either compiler
implements λG's semantics. They say what a correct compiler may do (drop
checks the typing justifies, mark the right parameters `restrict`) and
give the per-build checker a proved-sound judge.

### 5.2 Checked per build: bounds-check removals

Both compilers can write a certificate for every check they remove, and
`bcecheck` (`lake build`) judges it. Upstream goose needs the `--bce-cert`
patch (`~/Dev/Goose/patches/bce-certificates.patch`; a build is
`~/Dev/Goose/goose-bce.git/build/goose`); goosew needs
`~/Dev/Goose/patches/goosew-bce-cert.patch`, which was made on
goose-to-wasm 63e69002, the commit vendored until 2026-12-11. It does not
apply to the tree vendored now (`driver.goose` and `optimizer.goose`
changed upstream) and awaits a rebase; until then the certificate steps
use a goosew built from that commit:

```sh
git clone https://github.com/mewhhaha/goose-to-wasm /tmp/goosew-bce && cd /tmp/goosew-bce
git checkout 63e69002 && git am ~/Dev/Goose/patches/goosew-bce-cert.patch
cp ~/Dev/Goose/goose-lean.git/third_party/goosew/selfhost/main.build selfhost/   # macOS
goose build -O2 -o goosew selfhost/main.goose      # 80 s; stdlib/ is beside it
```

```sh
goosew kernel.goose --target c -O2 --header k.h -o k.c --bce-cert w.cert
.lake/build/bin/bcecheck w.cert
goose --check --bce-cert up.cert kernel.goose        # the patched upstream goose
.lake/build/bin/bcecheck up.cert
```

```
C 2 index kernel.goose:11 axpy
T v:i.9 0
T l:src.5 0
P
E 0 v:i.9 0 for@11
P
E v:i.9 l:dst.3 -1 for@11
E l:dst.3 l:src.5 0 cond@10
...
w.cert: 2 records
  accepted:    2 (index 2)
  rejected:    0
  unexplained: 0
  premises from the compiler: 5 (for 4, cond 1)
```

That is `src[i]`: `0 ≤ i` and `i ≤ len dst − 1` from the `for`, and
`len dst ≤ len src` from the `if` (its negation, past the `return`).
Upstream goose writes the same derivation for the same two checks. What
is validated is the arithmetic of each removal; the premises (that each
fact holds at the check) are the compiler's claim
(docs/bce-certificates.md, docs/goosew-certificates.md).

### 5.3 C to assembly: routes to shrink the trusted part

#### (a) CompCert

CompCert is a C compiler proved in Rocq (Coq) to preserve the semantics
of the programs it compiles, from its C subset to assembly (Leroy, CACM
2009). Checked in its sources (AbsInt/CompCert master, version 3.18, news
of 08/2026): `configure` has an `aarch64-macos` target ("AArch64, i.e.
Apple silicon, MacOS") and `x86_64-macos`; the licence is INRIA's
non-commercial licence (research, education, evaluation) or a commercial
agreement with AbsInt. Not installed here; the assessment below is from
its manual and sources, and from preprocessing the generated C as CompCert
would (`examples/goosew/compcert-scan.sh`: `configure`'s aarch64-macos
preprocessor options, `-U__GNUC__ -U__clang__ '-D__attribute__(x)='
'-D__asm(x)=' ...`, and `driver/Frontend.ml`'s predefined macros, with the
same `cc` CompCert would call).

What is left after CompCert's preprocessing, in each file's own lines:

| | goosew `sumsq.c` | goosew `kernel.c` (`--header`) | goosew runtime unit | upstream `kernel.c` | upstream runtime |
|---|---|---|---|---|---|
| `__int128` | 19 | 19 | 3 | 3 | 3 |
| `__asm__` (labels) | 0 | 2 | 0 | 0 | 0 |
| `__thread` | 0 | 0 | 7 | 0 | 7 |
| `__atomic_*` | 1 | 0 | 1 | 0 | 2 |
| `__builtin_elementwise_sqrt` | 0 | 0 | 0 | 2 | 2 |
| `= {}` | 2 | 0 | 0 | 0 | 0 |
| `#pragma pack` | 2 | 0 | 2 | 2 | 4 |
| `__builtin_expect`, `clzll`, `ctzll`, `bswap16/32/64`, `popcountll`, `addcll`, `subcll` | 52 | 40 | 12 | 0 | 0 |

(`__builtin_offsetof` and `__builtin_va_*` also appear; they come from
clang's `stddef.h`/`stdarg.h`, CompCert has its own, and its parser
accepts both.)

**Rejected by CompCert's parser or elaborator** (checked against
`cparser/Lexer.mll`, `Parser.vy` and the manual, chapter 6):

1. **Asm labels on declarations.** `Parser.vy` has `asm` only as a
   statement. goosew's exports and direct externs (2.3) are asm labels
   (the preprocessing here erases `__asm(x)`, not the `__asm__(...)`
   goosew writes).
2. **`__int128`** is not a type to CompCert. goosew's prelude uses it
   unconditionally in its checked-arithmetic helpers
   (`g_checked_binary`, `g_signed_min`), even without `--debug`; both
   runtimes use it under `#elif defined(__SIZEOF_INT128__)`, and
   aarch64-macos's `configure` line does not undefine that macro
   (x86_64-macos's does), so the guarded code is seen too. The runtime
   already has a no-`__int128` path for TinyCC (`GS_HAVE_U128 0`).
3. **`__thread`** (thread-local storage) and **`__atomic_*`**: neither is
   in CompCert. The thread-locals are under the runtime's
   `GS_NEED_THREADS` (on in the separate runtime unit); the atomics are in
   two helpers (`gs_end_first`, and a counter in upstream's seeding). CompCert predefines `__STDC_NO_THREADS__` and
   `__STDC_NO_ATOMICS__`.
4. **`__builtin_elementwise_sqrt`** (upstream): chosen by
   `__has_builtin`, which the preprocessor answers, and the preprocessor
   is clang. CompCert has `__builtin_fsqrt`/`__builtin_sqrt`.
5. **`= {}`** (goosew): C23's empty initializer; `Parser.vy`'s
   `initializer_list` is non-empty.
6. **Struct arguments and results by value**: rejected unless
   `-fstruct-passing`, which the manual (3.2.9) lists among the
   source-to-source transformations that "are not formally verified yet".
   goosew passes every slice by value (`GSlice`, `GForeignSlice`), and so
   do upstream's exports (`sl_i64`); upstream's internal functions take a
   pointer and a length.
7. **Inline `asm` statements** (`cpuid`, `xgetbv`, `divq`) are x86-only
   and so not compiled for aarch64; with `-finline-asm` CompCert accepts
   `asm` statements, at the cost the manual states ("can ruin all the
   semantic preservation guarantees").

**Accepted, but outside the theorem.** CompCert's guarantee is for
programs whose behaviour its C semantics defines. Checked in
`common/Values.v` and `common/Memory.v`:

- Integer arithmetic on a pointer cast to `uintptr_t` is defined for
  `+`/`-` with an integer (`addl (Vptr b ofs) (Vlong n) = Vptr b (ofs+n)`
  on 64-bit targets), so goosew's `base + i*width` is fine. Bitwise
  operations on one are `Vundef` (`andl` is defined on two `Vlong`s only):
  the runtime's aligned allocator (`(uintptr_t)raw ... & ~(uintptr_t)127`)
  and its address-mixing entropy fallback are undefined in CompCert's
  semantics. So is comparing a pointer-derived value with an integer
  constant, which is what goosew's per-function `g_stack_check` does.
- Every load and store must be aligned (`valid_access` requires
  `align_chunk chunk | ofs`). Upstream goose's C relies on
  `__attribute__((aligned(1)))` typedefs (`gs_i64`) and `#pragma pack(1)`
  for Goose values that may start at any byte; CompCert's preprocessing
  erases `__attribute__` entirely, and `#pragma pack` is not among its
  pragmas (manual 6.1), so it would compile those accesses as aligned ones:
  defined only when the value happens to be aligned. goosew's `memcpy`
  loads and stores have no such problem (its `g_copy` is
  `__builtin_memcpy` under GCC and Clang and plain `memcpy` for any other
  compiler, CompCert included).

**What a "CompCert mode" in either compiler would need**, from the above:
export and extern names without asm labels (plain C names, as upstream
uses); no `__int128` in the emitted prelude (the TinyCC paths exist);
`{0}` for empty initializers; slices as pointer and length parameters, and
results through out-parameters (upstream already does the former
internally); for goosew, the stack check out of line, or replaced by
guard pages as upstream does; for upstream, alignment through `memcpy` or
`__builtin_memcpy_aligned` instead of `aligned(1)` and `pack`; and a
single-threaded runtime variant (no `__thread`, no atomics). The runtime's
pointer tricks (allocator alignment, stack bounds, signal handling) are
easier left out than fixed: the separate-runtime split (`--header` plus
`--emit-runtime`) already gives the shape "program units by CompCert,
runtime unit by clang", with the runtime trusted. Size: a code-generation
flag and some dozens of changed emission sites per compiler; nothing that
touches the optimizers.

#### (b) Translation validation of what clang does

- **Alive2** (Lopes, Lee, Hur, Liu, Regehr, PLDI 2021) checks, per
  function, that an LLVM IR-to-IR optimization refines its input; it is
  bounded (loops unrolled to a bound) and does not handle
  inter-procedural transformations. It covers the optimizer, not the
  backend.
- **arm-tv** (Berger, Briles, Moradi, ..., "Translation Validation for
  LLVM's AArch64 Backend", OOPSLA 2025) lifts the AArch64 assembly LLVM
  emits back to IR and checks it against the input with Alive2; it found
  dozens of miscompilations. With Alive2 for the optimizer, that covers
  clang's middle and back end for arm64, per function, bounded. Neither is
  installed here, and the front end (C to IR) stays trusted.

#### (c) Proving the generated code itself

goose-crypto-verif proves goose's generated C, as the LLVM IR `clang -O0`
makes of it, equal to Cryptol specifications with SAW (its README and
VERIFIED.md: SHA-2, SHA-3, ML-KEM, ChaCha20-Poly1305, X25519, P-256, ...),
trusting goose, clang -O0's translation and LLVM's backend. Here the same
method on `kernel.goose`'s `sum_sq`, through both compilers
(`examples/goosew/saw/`, SAW 1.6, LLVM 20):

**goosew's C at LLVM -O0** (`sum_sq_llvm.saw`):

```sh
bin/goosew kernel.goose --target c -O2 --standalone --header kernel.h -o kernel.c
/opt/homebrew/opt/llvm@20/bin/clang -g -O0 -emit-llvm -c kernel.c -o kernel.bc
saw sum_sq_llvm.saw
```

```
Applied override! g_stack_check
Checking proof obligations g_fn2...
Proof succeeded! g_fn2
```

for every length 0 to 9 and all element values, with memory safety
(SAW fails on any read outside the slice). SAW accepts the address inside
goosew's integer `GRef` (its pointers and bitvectors share a
representation). Assumed, not proved: `g_stack_check` does nothing
(`llvm_unsafe_assume_spec`).

**Upstream goose's x86-64 machine code** (`sum_sq_x86.saw`): SAW's
`llvm_verify_x86` (experimental) verifies the machine code of a function
in an x86-64 ELF file, so nothing of clang is trusted for it. SAW has no
AArch64 counterpart (`llvm_verify_aarch64` does not exist), so this is an
x86-64 Linux build, made on the Mac with zig's clang:

```sh
goose -o up.c kernel.goose --standalone --header up.h
zig cc -target x86_64-linux-musl -O2 -fno-vectorize -fno-slp-vectorize -fno-inline-functions -c up.c -o up.o
zig cc -target x86_64-linux-musl -static main.c up.o -o kernel.elf
/opt/homebrew/opt/llvm@20/bin/clang -target x86_64-unknown-linux-gnu -ffreestanding -O0 -emit-llvm -c caller.c -o caller.bc
saw sum_sq_x86.saw
```

```
Found symbol at address 0x100f490, building CFG
Simulating function "sum_sq_g" (at address 0x100f490)
All goals succeeded
```

(once per length, 0 to 9; under a second in all). The code proved is
clang -O2's, unrolled by four:

```
000000000100f490 <sum_sq_g>:
 ...
 100f4c0:      	movq	(%rdi,%rdx,8), %r8
 100f4c4:      	movq	0x8(%rdi,%rdx,8), %r9
 100f4c9:      	imulq	%r8, %r8
 100f4cd:      	addq	%rax, %r8
 100f4d0:      	imulq	%r9, %r9
 ...
```

The conditions, each found by a failed attempt:

- `-fno-vectorize -fno-slp-vectorize`: the vectorized build uses
  `pmuludq`, which SAW's x86 model does not have ("Unsupported
  instruction").
- `-fno-inline-functions`: the proof is of `sum_sq_g`; the export wrapper
  around it writes a global (`gs_entry_state`), which SAW's x86 verifier
  would not let it write ("Memory store failed ... marked as readonly"),
  and which it found at all only after `-fno-zero-initialized-in-bss`
  (it does not see `.bss` symbols).
- A wrong specification is rejected: with `x * x + 1` the proof for n = 0
  succeeds (both sides are 0) and the one for n = 1 fails, and SAW stops
  there with status 2; with a length one too large, "Error during memory
  load".

**goosew's machine code is blocked by its stack check.** The same build
of goosew's C keeps `g_fn2` (with the signature change of 3.2), but its
inlined `g_stack_check` subtracts a global from the frame address and
compares the result with a constant; SAW's memory model, like CompCert's,
does not define that comparison (`undefined_ptr_cmpbool_: True`), so the
proof goes down the panic path and fails. There is no macro to turn the
check off; a goosew option to omit it, or to keep it out of line so a
proof can assume it, would remove the obstacle.

#### (d) The WebAssembly route

WebAssembly has a formal semantics in its standard and mechanised ones:
WasmCert-Isabelle and WasmCert-Coq/Rocq ("Two Mechanisations of
WebAssembly 1.0", Watt, Rao, Pichon-Pharabod, Bodin, Gardner, FM 2021; now
Wasm 2.0 with an extracted, verified-type-checker interpreter in
WasmCert-Rocq), Iris-Wasm (PLDI 2023), and SpecTec ("Bringing the
WebAssembly Standard up to Speed with SpecTec", PLDI 2024), the DSL the
standard is now written in, which generates the prose and formal rules.
So a proof that a Goose compiler preserves λG's semantics into Wasm's has
a precise, mechanised target, much smaller than C's (no undefined
behaviour, no pointer provenance: one linear memory of bytes, integer
addresses, defined traps). goosew's direct Wasm backend is the
implementation to imitate: `codegen.goose` (13,000 lines) and `wasm.goose`
(700), against about 8,300 for the C backend (`codegen_c*.goose`).

The Wasm-to-native step is then the trusted part, or verified separately.
What exists: vWasm (Bosamiya, Lim, Parno, "Provably-Safe Multilingual
Software Sandboxing using WebAssembly", USENIX Security 2022), a Wasm to
x86-64 compiler in F* proved to sandbox, not proved to preserve meaning;
otherwise engines (V8, wasmtime/Cranelift) are trusted, and translating
Wasm to C (wabt's wasm2c) and compiling that with CompCert moves the trust
to wasm2c. Also, goose-lean is in Lean and the mechanised Wasm semantics
are in Isabelle and Rocq; a Lean proof needs a Lean Wasm semantics first
(or SpecTec's output for one).

### 5.4 Recommended path to "verified assembly"

1. **Now, per kernel, no compiler changes** (days per kernel, as
   goose-crypto-verif's history shows). Write the Goose kernel with an
   `export fn`, keep its certificates checked (`--bce-cert`, `bcecheck`),
   and prove it with SAW at LLVM -O0 against a Cryptol spec, as
   `examples/goosew/saw/sum_sq_llvm.saw` does. Trusted: the front end that
   wrote the C, clang -O0's translation, LLVM's backend. Through upstream
   goose this needs nothing new; through goosew it needs the stack-check
   assumption.
2. **When the shipped machine code must be the proved thing** (small, per
   kernel, x86-64 only): build upstream goose's C for x86-64 without
   vectorization and with the kernel out of line, and prove the machine
   code with `llvm_verify_x86`, as `sum_sq_x86.saw` does. Nothing of clang
   is trusted for that function; SAW's x86 model is. On arm64 the
   equivalent today is arm-tv on the same function (bounded, and not yet
   tried here).
3. **A CompCert mode in one compiler** (weeks: section (a)'s list, mostly
   in code emission). With it, compile the program units with CompCert
   (aarch64-macos is a CompCert target) and the runtime with clang. The
   C-to-assembly step is then proved for the program's code, and the SAW
   proofs of step 1 can be run on the same C (SAW on clang's IR, CompCert
   on the C; the link between them is the C semantics, with clang -O0's
   front end still trusted for the proof). Upstream goose is the nearer
   starting point (C names, pointer-and-length slices, no stack check per
   function); its blocker is the `aligned(1)`/`pack` reliance. The licence
   allows research and evaluation use only.
4. **Longer term, the Wasm route** (months to years: a verified compiler).
   A proof, in Lean, that a Goose-to-Wasm translation of λG preserves its
   semantics, against a Lean Wasm semantics; λG's soundness and erasure
   theorems then carry to the Wasm. The Wasm-to-native step stays trusted
   unless a verified Wasm compiler with a semantic preservation theorem
   appears (vWasm proves sandboxing only).

What none of these covers: the runtime (allocator, stacks, signals,
printing), the C library and the OS; and the front end's other decisions
(type checking, lifetimes, inlining), which stay trusted until a compiler
is proved against λG.

## Sources

Checked (read for this note):

- CompCert sources: [`configure`](https://github.com/AbsInt/CompCert/blob/master/configure)
  (targets, preprocessor options), [`driver/Frontend.ml`](https://github.com/AbsInt/CompCert/blob/master/driver/Frontend.ml)
  (predefined macros), [`cparser/Lexer.mll`, `Parser.vy`](https://github.com/AbsInt/CompCert/tree/master/cparser),
  [`common/Values.v`](https://github.com/AbsInt/CompCert/blob/master/common/Values.v),
  [`common/Memory.v`](https://github.com/AbsInt/CompCert/blob/master/common/Memory.v),
  [`LICENSE`](https://github.com/AbsInt/CompCert/blob/master/LICENSE), `VERSION` (3.18),
  and [compcert.org](https://compcert.org/) (news of 3.18).
- CompCert manual, [chapter 3](https://compcert.org/man/manual003.html)
  (3.2.9, language support options) and
  [chapter 6](https://compcert.org/man/manual006.html) (pragmas,
  attributes, built-ins, inline assembly).
- X. Leroy, "Formal verification of a realistic compiler", CACM 52(7),
  2009: [paper](https://xavierleroy.org/publi/compcert-CACM.pdf).
- N. P. Lopes, J. Lee, C.-K. Hur, Z. Liu, J. Regehr, "Alive2: Bounded
  Translation Validation for LLVM", PLDI 2021:
  [paper](https://www-old.cs.utah.edu/~regehr/alive2-pldi21.pdf),
  [AliveToolkit/alive2](https://github.com/AliveToolkit/alive2).
- R. Berger, M. Briles, N. B. Moradi et al., "Translation Validation for
  LLVM's AArch64 Backend", OOPSLA 2025 (PACMPL 9, DOI 10.1145/3763147):
  [paper](https://www2.cs.utah.edu/~regehr/papers/arm-tv.pdf).
- C. Watt, X. Rao, J. Pichon-Pharabod, M. Bodin, P. Gardner, "Two
  Mechanisations of WebAssembly 1.0", FM 2021:
  [paper](https://www.cl.cam.ac.uk/~jp622/two_wasm.pdf);
  [WasmCert-Coq/Rocq](https://github.com/WasmCert/WasmCert-Coq).
- D. Youn et al., "Bringing the WebAssembly Standard up to Speed with
  SpecTec", PLDI 2024:
  [arXiv 2311.07223](https://arxiv.org/abs/2311.07223) (the earlier
  version), [PLDI page](https://pldi24.sigplan.org/details/pldi-2024-papers/64/Bringing-the-WebAssembly-Standard-up-to-Speed-with-SpecTec).
- J. Bosamiya, W. S. Lim, B. Parno, "Provably-Safe Multilingual Software
  Sandboxing using WebAssembly", USENIX Security 2022:
  [paper page](https://www.usenix.org/conference/usenixsecurity22/presentation/bosamiya).
- SAW 1.6: `:h llvm_verify_x86` in its REPL, and the runs above.
- goose-crypto-verif's README and VERIFIED.md (the SAW setup).

Recalled, not checked here: Iris-Wasm (Rao et al., PLDI 2023, cited by
the WasmCert-Rocq README); C. Watt, "Mechanising and Verifying the
WebAssembly Specification", CPP 2018 (the first Isabelle mechanisation);
that wabt's `wasm2c` translates function bodies (it is not installed).
