# `noalias` for slices

Phase 2, item 4, first part: which slice parameters of a Goose function the
C backend may declare `restrict`, the Lean theorems that say it is sound, and
a draft compiler patch that does it. Lean files: `Goose/Noalias/Model.lean`,
`Goose/Noalias/Restrict.lean`, `Goose/Noalias/Examples.lean`.

References below are to goose at commit `307aa515`, the upstream head this
work was done against.

## What Goose's rules give, and what they do not

**Goose has no aliasing rules.** The spec says so in as many words: "The
surface language has no lifetime annotations and no aliasing or exclusivity
restrictions. Aliased references are allowed" (`docs/goose_spec.md:3909`,
§9.1; also `docs/reference.md:2153` and `docs/goose_spec.md:35`, "It does
*not* mean Rust-style aliasing control"). `const` does not help either: it is
a property of a view, not of the storage (§9.5, `docs/goose_spec.md:4136`),
and "a parameter declared `T[:]` accepts either" a writable or a read-only
view (`docs/reference.md:1158`). So this program is legal, and passes one
function a writable and a read-only view of one array that overlap:

```goose
fn addto(dst: i64[:], src: const i64[:]) {
    for i in 0..dst.len { dst[i] += src[i]; }
}

fn main() {
    var a: i64[>..] = [1, 2, 3, 4, 5, 6, 7, 8];
    addto(a[1..], a[..7]);   // prints [1, 3, 6, 10, 15, 21, 28, 36]
    print(a);
}
```

It computes prefix sums, because each `dst[i]` is the next `src[i + 1]`.
With `restrict` on `dst`, clang vectorizes the loop to load `src` before it
stores `dst`, and the result is `[1, 3, 5, 7, 9, 11, 13, 15]`
(`addto_seq_ne_vec` in the examples). **No signature makes a slice
parameter `restrict`.**

**What does is the compiler's specialization.** Every function is compiled
once per combination of argument types and *reference roots*
(`docs/goose_spec.md:4366`, §10.2). A root is the variable whose storage
bounds a reference or slice; it is *exact* when that variable's own storage
holds the target (§9.2, `docs/goose_spec.md:3914`), and the spec lists "the
compiler's proof that two references name different arrays" among the uses
of exactness (`docs/goose_spec.md:3938`). In the compiler, `GetOrCreateSpec`
groups the arguments of a call into *root classes*: exact arguments with the
same root share one, and every other argument gets a class of its own
(`classify`, `src/typecheck_calls.h:1570`, and the comment at 1576). Whether
a class was exact at every call site is `RootArg::exact`
(`src/ast.h:2043`). The stack-top cache already rests on "two exact roots
that differ are two variables" (`RefTopsOk`, `src/codegen_emit.h:275`).

That is not yet enough, because a class can stand for one of the *caller's*
parameters, which may be anything its own caller passed. In

```goose
var g: i64[8] = [1, 2, 3, 4, 5, 6, 7, 8];
fn viaglobal(x: i64[:]) { addto(x[1..], g[..7]); }
// main: viaglobal(g);
```

`addto`'s two arguments are in different classes, both exact, and overlap.
The compiler's `concrete` flag (`src/ast.h:2059`) is meant to catch this,
but it is computed for resizable and root-struct references only: for
slices it is set for a global beside a caller's class
(`src/typecheck_calls.h:1787`). The same happens with a nested function that
passes its parameter beside a variable of the function it is nested in.

**The cases, precisely.** Two slice parameters of one specialization may
view overlapping storage when, at some call site that reaches it,

1. both arguments are rooted at the same variable (one class), as in
   `addto(a[1..], a[..7])`;
2. one is not exactly rooted: a slice loaded out of a field, an element or a
   global, or a value that may be one of several (a merge);
3. one is the class of a caller's parameter and the other a global, or a
   variable of an enclosing function, which the caller's caller may have
   passed as that parameter (`viaglobal` above);
4. it is a recursive back edge: the body is reused "whatever the roots"
   (`src/typecheck_calls.h:1836`), so `rec(p[1..], p[..n])` runs the body
   checked for two distinct arrays;
5. two specializations are merged into one C function because their C is
   the same (`MergeSpecs`, `src/codegen_merge.h:40`): `addto(a, b)` and
   `addto(a[1..], a[..7])` have different keys but one body.

And even a parameter that no other parameter overlaps is not `restrict` if
the body reaches its storage another way:

6. through a global the body names (`addg(gbuf[1..], b)` whose body reads
   `gbuf[0]`);
7. through a captured variable: a function value or a nested function that
   writes the caller's array (`apply(a) { a[0] = 5; }`, where the block's
   `a` arrives as a free variable beside `dst`);
8. through a slice or reference loaded out of what another parameter
   reaches (`struct H { s: i64[:] }`, `viah(dst: i64[:], h: H&)` reading
   `h.s[0]` after writing `dst[0]` returns the new value).

All eight are real: each was compiled and run, and the patched compiler
gives none of them `restrict`.

**How slices reach C.** A slice parameter is passed as two scalars, a
`void *` data pointer and an `int64_t` length (`ParamFields`,
`src/codegen_frames.h:492`), and reassembled into a local `sl_T` at entry.
Before this work the backend wrote `__restrict` in two places, both for
by-value copies: a large by-value parameter passed by address
(`src/codegen_frames.h:589`) and a fresh result destination (`:635`).
Never on a slice.

## The rule

At each call site, each pointer argument (slice, reference, or a value
holding one) is placed as one of (`SRoot` in `Model.lean`; `NoteNoaliasArgs`
in the patch):

| `SRoot` | the argument is exactly rooted at … |
|---|---|
| `local v` | variable `v` of the calling activation (a root struct's component counts as its owner) |
| `param k` | the class of the calling specialization's parameter `k` |
| `glob g` | global `g` |
| `static` | static data: a string literal |
| `other` | anything else: an inexact root, a variable of an enclosing function, a class of another specialization, a pool, a grow-shrink array, a byte view, an argument that points nowhere yet |

An argument is **noalias** (`argOK`) when it is `local v`, or `param k` with
`k` noalias in the caller, and it is apart from every other pointer
argument: a `local v` is apart from everything but another `local v` (it was
created in this activation, after everything else the call can name); a
`param k` is apart from locals, other parameters' classes, globals and
static data. `other` is apart from nothing. A specialization's parameter is
noalias when every call site that reaches it says so (ANDed, as `exact` is),
and a `param k` dependency is settled as a greatest fixpoint after checking,
as `concrete` is.

Its slice parameters become `restrict` where, in addition, the body reaches
memory only through its parameters, its own variables and globals
(`FnSpec::restrictok`): a body of its own (not extern or exported, not a
worker's entry, not nested, no function values), and every parameter flat,
or a reference or slice to a flat fixed-size pointee, so that no reference
is ever loaded out of what the parameters reach. A global cannot hold a
reference to a local (the store rule, §9.2, `docs/goose_spec.md:3947`), so
globals reach only globals, and a noalias parameter is never rooted at one.

On the examples: `addto(a, b)` passes both, `addto(a[1..], a[..7])` neither;
`addg(gbuf[1..], b[..7])` passes `src` only; `viaglobal(g)` refuses `x`, so
its inner call passes neither; `twoparams(a, b)` passes both and, inside it,
`addto(p[1..], q[..7])` passes both again, while `addto(p[1..], p[..7])`
does not; the recursive back edge, the holder and the captured array get
nothing.

## What is proved

All in `Goose/Noalias/`. `#print axioms` on each theorem lists at most
`propext` and `Quot.sound`: no `Classical.choice`, no `sorry`, no
`native_decide`, no `bv_decide`.

**The model** (`Model.lean`). Storage is a set of allocations (`Loc`):
globals, static data, and variable `v` of activation `a`, activations
numbered in the order they begin. A slice is a view `(root, off, len)` of one
allocation, covering the cells `(root, off) … (root, off + len - 1)`. A
`Frame` is one activation of a specialization: its number, its pointer
arguments' views, and the parameters accepted as noalias. `Faithful` says
the static placement of a call site matches the views the call passes:
`local v` views the caller's own variable `v`; `param k` views what the
caller's parameter `k` views; `glob g` global `g`; `static` a literal;
every argument views storage that exists while the caller runs. `Inv` is the
invariant of a frame: every argument views storage older than the
activation, and a noalias parameter views a variable that no other
parameter views.

- `disjoint_of_root_ne`: views of distinct allocations are disjoint, whatever
  their offsets and lengths. `shifted_views_overlap`: `a[1..]` and `a[..7]`
  are not.
- `call_inv`: if the caller's frame satisfies `Inv`, the call site's
  placement is `Faithful`, the callee's activation is newer, and the
  callee accepts no more than `argOK` allows, the callee's frame satisfies
  `Inv`. `argOK_mono`: the rule is monotone in what the caller accepted, so
  ANDing over call sites and the fixpoint only make it safer.
- `Reach.inv`: every frame reachable from `main` by such calls satisfies
  `Inv`.
- **`disjoint_of_inv`, `disjoint_of_reach`** (the disjointness theorem): in
  such a frame, a noalias parameter's view is disjoint from every other
  parameter's view.

**The contract** (`Restrict.lean`). A specialization's body is a small
imperative language: integer locals, loads and stores `b[i]` through a
*base* `b` (parameter `k` and any view derived from it, a global, or one of
the body's own arrays), sequencing, `if`, and counted `for` loops. The
evaluator checks bounds as Goose does (an out-of-range index stops the run)
and records each access with the base it went through. A call is its
callee's body run in place, its accesses recorded through the bases its
arguments came from: that is what C's "based on" means across a call.

- `Stmt.exec_faithful`: every recorded access lies in its base's allocation.
- **`exclusive`**: in a frame satisfying `Inv`, every access the body makes
  to a cell of a noalias parameter's allocation goes through that
  parameter.
- **`restrict_contract`**, `restrict_contract_reach`: so the body meets C11
  6.7.3.1 ¶4 for every noalias parameter: if a cell is accessed through it
  and modified by any means, every access to the cell is through it
  (`RestrictOK`).
- `write_comm`, `read_write_other`: on different cells, two writes commute
  and a read does not see a write: the reorderings the C compiler makes
  under `restrict`.

**The examples** (`Examples.lean`): `addto_ab`, `addto_overlap`,
`addto_global`, `via_param_global` and `via_params` evaluate the rule on the
call sites above by `decide`. `addto_seq_eq_vec`: with two arrays, the loop
element by element and in the vectorizer's order (every load of `src` first)
compute the same. `addto_seq_ne_vec`: on `a[1..]` and `a[..7]` they do not,
and `overlap_breaks_contract`: that execution breaks the contract.
`ab_reach` and `ab_contract` apply the theorems to `addto(a, b)` from
`main`.

## What is modelled of C, and what is assumed

Modelled: C's object model as far as `restrict` needs it. Each variable is
an object of its own, distinct objects share no byte, and in-bounds pointer
arithmetic stays inside its array object (C11 6.2.4, 6.5.6 ¶8); Goose's
bounds checks, or the proved eliminations of item 3, keep every access in
bounds. The contract is C11 6.7.3.1 ¶4, stated over the accesses of one
execution of the function's block (`RestrictOK`).

Assumed of C, not proved:

- C11 6.7.3 ¶8: the intended use of `restrict` is to promote optimization,
  and "deleting all instances of the qualifier from all preprocessing
  translation units composing a conforming program does not change its
  meaning". So an execution that meets the contract means the same with or
  without `restrict`; that is how "adding `restrict` does not change the
  program's meaning" follows from `restrict_contract`.
- clang implements `restrict` on a parameter as LLVM's `noalias`, whose
  contract (LLVM LangRef) is the same as 6.7.3.1 ¶4 for the function's
  execution, and keeps it as scoped alias metadata when it inlines.
- 6.7.3.1 ¶4's clause on a restrict pointer assigned from another one holds
  without proof: a callee's block always begins after its caller's.
- A parameter's qualifiers are not part of the function's type (C11 6.7.6.3
  ¶15), so prototypes without `restrict` match definitions with it.

Assumed of the compiler, not proved (the same status as the premises of
item 3's certificates):

- `Faithful`: that its root tracking places arguments correctly: an exact
  root's storage holds the view, a class stands for the caller's parameter,
  a variable's `ownerspec` is the activation that owns it. **Since item 7
  this is a theorem of λG with a store** (`Goose/Ref/Noalias.lean`,
  docs/references.md section 5): there the call rule requires a call's
  placement to be the one its arguments' static roots give, the state
  typing keeps every reference at one of its roots, and so the placement is
  faithful (`call_faithful`), every activation of a run is `Reach`
  (`reach_of_run`), and the theorems here hold of real runs
  (`noalias_of_run`, `restrict_of_run`). What stays trusted is that the
  compiler's placement (`NoteNoaliasArgs`, `classify`) is the one the
  model's roots give for the program's translation into the calculus.
- That the body condition (`NoaliasBodyOk`) means what the model's `Base`
  assumes: the body reaches memory only through its parameters, its own
  variables and globals.
- The store rule: no global holds a reference to a local. (In the store
  layer it holds trivially: the store holds no references.)
- That every call reaching a specialization goes through `GetOrCreateSpec`,
  which ANDs `noalias` over call sites, and that a back edge whose classes
  differ from the key (`rootsok` false) clears it.
- That `MergeSpecs` keeps `restrict` on a merged function's parameter only
  where every copy has it.

Left for item 7 (references): relating `Faithful` to λG's typing; strong
updates; resizes during a call (the patch excludes resizable pointees
instead); `restrict` on `T&` parameters; threads (worker entries are
excluded, and the model has one thread). Item 7 did the first two, and the
third in the model: its calls pass references to cells and grow-only
arrays (`T&` parameters), a callee may `push` and `pop` through them, and
`Faithful` and the frame invariant hold throughout (`reach_of_run`).
`restrict` on `T&` parameters needs the compiler patch to emit it and the
body model (`Restrict.lean`) to allow resizes; threads stay out.

## The compiler patch (draft)

`~/Dev/Goose/patches/noalias-slices.patch`, one commit on branch `noalias`
of a fresh clone of upstream (`goose-noalias.git`); its description, with
the measurements, is `noalias-slices.md` beside it.

- `src/ast.h`: `RootArg::noalias` and `nadeps`, `FnSpec::restrictok`.
- `src/typecheck_calls.h`: `NoteNoaliasArgs` (the rule, at every call
  site), `NoaliasBodyOk` (the body condition), and the AND at reuse, which
  a back edge with other classes than the key's clears.
- `src/typecheck.h`: the fixpoint and `restrictok`, in
  `SettleParamRootExactness`.
- `src/codegen_frames.h`: `void *__restrict` on a slice's data pointer in a
  definition (not in prototypes), where both hold.
- `src/codegen_merge.h`: copies whose C differs only in that still merge,
  and the kept copy keeps it only where every copy has it. Otherwise a
  global-rooted and a local-rooted copy of a function no longer merge,
  which `test/codegen/merged_specs.goose` checks.
- `test/codegen/noalias_slices.goose`, with a check in `run_tests.py`: the
  eight cases above and the accepted ones, parameter by parameter, plus a
  recursive back edge that keeps the key's classes (stays `restrict`, by the
  fixpoint), a function called both ways (merged, no `restrict`), and two
  temporaries (not placed as variables of the activation: no `restrict`).

On macOS arm64 (Apple clang 21), goose's suite (`run_tests.py --profile
baseline --cc native --require-clang`) and `samples/run_samples.py` pass.

**Measurements** (seven kernels over two or three slices, 256 to 1M
elements, best-of-25-blocks timing, median of 15 runs). With each kernel a
C function, a matrix-vector product gains 4-22%: `y[i]` stays in a
register instead of being stored every inner iteration. Kernels clang
already vectorizes behind a run-time overlap check (`axpy`, a scale, a hex
encoder) only lose the check: no measurable change. A checksum into
`sum[0..2]` sinks its stores out of the loop but is bound by its add chain:
no change. A 3-tap blur is 10-18% *slower* below 64K elements: with
`restrict` clang reuses `src[i+1]` across iterations and vectorizes the
resulting recurrence, which is slower on this core than reloading. And
with goose's default `-O2`, goose inlines five of the seven kernels into
their caller, where no parameter is left to qualify and clang ignores
`restrict` on a local pointer: everything within noise.

## Next steps

- The inlined form: keep the fact when goose inlines a kernel, for instance
  by not inlining a loop kernel whose parameters are noalias, or by having
  clang see a call (an `always_inline` C function keeps `noalias` as scoped
  metadata after clang inlines it).
- `restrict` on `T&` parameters to flat pointees, and on fat references,
  once item 7 models references.
- Ranges: `__builtin_assume(0 <= i && i < len)` from index types
  `u32 in a` and from refinements, and lengths that the BCE certificates
  prove.
- Alignment: `__builtin_assume_aligned` where Goose's layout guarantees it
  (data-stack allocations, element sizes).
- Done in item 7: `Faithful` is a theorem about the store layer's typing
  (`call_faithful`, `reach_of_run`). Left: slices as views with offsets in
  the store layer, so the views the noalias model takes are the ones the
  semantics passes, not only their roots.
