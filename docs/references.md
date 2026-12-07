# References, mutation and a store

Phase 2, item 7. This note says what Goose's rules on references and
mutation are (section 1, with the evidence), how λG gains a store to model
them (section 2), what is proved (section 3), and what the store layer
closes of items 3 and 4 and what it leaves open (sections 4 and 5).

References are to goose at commit `307aa515` (`~/Dev/Goose/goose.git`),
the commit items 3 and 4 were done against: `docs/goose_spec.md` (the
spec), `docs/reference.md` (the reference) and `src/` (the compiler).

## 1. Goose's rules

### 1.1 Variables: `let` and `var`

- `let` forbids assigning the *name* as a whole, not writing its contents:
  "`let` forbids only assigning that name or field as a whole. The
  *contents* of a `let` array or struct are as writable as their type
  says" (spec §4.4, `docs/goose_spec.md:1500`; reference
  `docs/reference.md:182`). `var` makes the name assignable. The checker:
  `NoLetAssign` ("cannot assign to let", `src/typecheck_flow.h:3198`) and
  `NoLetReassign` (`:3205`).
- Read-only contents come from the type, `const T`, not from the binding
  (spec §9.5, `docs/goose_spec.md:4136-4160`).
- **Parameters are `let` bindings** ("they are not reassigned, and their
  contents are as writable as their type says", spec §7.1,
  `docs/goose_spec.md:2663`; `docs/reference.md:3209`). `var b: f64` makes
  a by-value parameter a reassignable local.
- Value semantics (spec §4.1, `docs/goose_spec.md:1202`): a variable owns
  its value inline. Fixed-size values (scalars, structs, references,
  slices) are copied at every destination; copying a reference or slice
  copies the reference, never the pointee. Non-fixed values (resizable
  arrays) are never copied implicitly: an lvalue of one binds by reference.

### 1.2 References `T&`, writes and `.=` rebinding

- A reference is one machine address, no arithmetic, no casts, never
  dangling (spec §3.8, `docs/goose_spec.md:733`).
- **References are transparent**: "an expression that denotes a reference
  behaves as its pointee in every value context. Reads, arithmetic,
  comparisons …, passing to a by-value parameter, and `print(r)` all
  operate on the target. There is no dereference operator"
  (`docs/goose_spec.md:736`). The checker "decays" a reference to its
  pointee everywhere but a binding destination (`src/typecheck.h:9-13`).
- **`=` writes the pointee**: "`r = v` (and `r += v`, `r++`, …) write the
  pointee, subject to writability" (`docs/goose_spec.md:748`); in the
  checker, `=` through a reference-typed location is `PointeeAssign`
  (`src/typecheck_flow.h:2913-2916`).
- **`.=` rebinds**: "`r .= &x` updates the reference *value* itself,
  rather than writing through it. `.=` applies to any reference-typed
  location: variables (subject to their `let`/`var`), fields and elements"
  (`docs/goose_spec.md:751-754`). `let r .= e;`/`var r .= e;` declare a
  reference to `e` (`:766`). "`let` on a reference variable means it does
  not rebind, not that its pointee is const: `let r .= xs[i]; r = 5;`
  writes the element" (`:772-773`). The checker: `CheckRebind`
  (`src/typecheck_flow.h:2985`), "cannot rebind let" (`:2995`).
- Binding contexts: a reference-typed parameter binds an lvalue of the
  pointee type by reference without `&` (`fn inc(n: i64&)` is called as
  `inc(n)`, spec §7.2, `docs/goose_spec.md:2765`); an inferred `let x = r`
  copies a fixed-size pointee (`:780-788`).
- `r1 .== r2` compares addresses, `==` the pointees (`:774`).

### 1.3 Arrays, slices, and what resizes do to existing views

- A slice `T[:]` is a reference plus an element count into a root; writes
  through a slice are legal when its provenance is writable (spec §3.10,
  `docs/goose_spec.md:1069`). "Slices never grow; shrinking a slice
  (re-slicing) is always safe" (`:1095`). "A slice of a grow-only
  resizable taken before growth remains valid (it does not include the new
  elements)" (`:1114`). Indexing is bounds-checked against the slice's own
  length (`:1094`).
- **Grow-only `[>..]`**: "A grow-only array can shrink, but never while a
  reference or slice into it can be live. Memory below the top never moves
  … a bound on the length holds across every `push`" (spec §5.1,
  `docs/goose_spec.md:1554-1557`). Shrinks (`pop`, `pop_n`, `resize`
  downward, `clear`, a whole assignment) are legal exactly where nothing
  live refers *into* the array (`:1579`). A reference to the *whole*
  array is not a reference into its elements and may stay live across a
  shrink (`:1606-1607`): its target's length changes under it.
- Shrinks below empty abort at run time: "`pop` on an empty array, `pop_n`
  of more elements than the array holds, `resize` to a negative length"
  (`docs/goose_spec.md:408-410`; §9.3, `:4094`). A completed `pop` proves the
  array was non-empty (§10.5, `:4499-4501`).
- **Index types never shrink their array**: "`pop`, `pop_n`, `resize`,
  `clear` and a whole assignment of it are errors anywhere, directly or
  through a reference parameter … Its length only grows, so a value once in
  range stays in range" (spec §3.11, `docs/goose_spec.md:1184-1188`).
- Evaluation order is left to right everywhere: operands, arguments, field
  initializers (`docs/goose_spec.md:202`). A call's receiver (`r` in
  `r.push(x)`, which is `push(r, x)`, `:443`) is evaluated before its
  arguments, which is the rule goosew's `#pre` names follow
  (docs/goosew-certificates.md).

### 1.4 No aliasing restrictions (spec §9.1)

"The surface language has no lifetime annotations and no aliasing or
exclusivity restrictions. Aliased references are allowed: without
shared-memory concurrency, and given the layout rules of §3/§5, aliasing
alone cannot break type safety. This outlives-rule is the only 'borrow
checker' the language has" (`docs/goose_spec.md:3906-3913`; also `:35`,
"It does *not* mean Rust-style aliasing control"). So two writable
references to one variable may coexist, and a function may be passed two
overlapping writable views (docs/noalias.md, `addto(a[1..], a[..7])`).
`const` is a property of a view, not of the storage (§9.5,
`docs/goose_spec.md:4136`).

### 1.5 Roots and per-root specialization (§9.2, §10.2)

- Every reference or slice has static roots: the variables that bound its
  target's lifetime. "A root is **exact** when that variable's own storage
  contains the target"; "Every root that a `&lvalue` creates is exact"
  (spec §9.2, `docs/goose_spec.md:3916-3923`). A merged value (an `if`'s
  branches, a variable's bindings, a function's returns) has every root of
  its alternatives (`:3989`).
- "A reference *variable* commits to the root of its first binding. `.=`
  may rebind it only within the same root, or to a root at the same scope
  depth … A rebind to a different root leaves the variable inexact … It
  also makes the variable a merged value" (`docs/goose_spec.md:4018-4033`).
- "Because functions are compiled in call-graph order and specialized per
  instantiation, roots are always statically known: a parameter's roots
  come from each call site, and a function is specialized per distinct
  root" (`:3924-3927`). §10.2: each function is compiled once per
  combination of argument types, reference roots, writability provenances
  and stacks (`docs/goose_spec.md:4366`). Exact roots serve "the
  compiler's proof that two references name different arrays" (`:3938`).
- The compiler groups a call's arguments into root classes
  (`GetOrCreateSpec`, `classify`, `src/typecheck_calls.h:1570`;
  `RootArg`, `src/ast.h:2000`).
- The store rule: a reference may be stored only where its pointee
  outlives the container (`docs/goose_spec.md:3947`), so no global holds a
  reference to a local.

### 1.6 What the type system guarantees, and what it does not

Guaranteed (spec intro, `docs/goose_spec.md:32-36`, and §9): no
out-of-bounds access (the run-time checks of §9.3, `:4078`, unless proved
unnecessary), no access to memory at a type other than the one it was
written with ("A reference/slice must not outlive the variable that owns
its target, and must never observe its target at a wrong type", §9.1,
`:3906`), no dangling references. A reference reaches only an array of its
own type (§10.5, `docs/goose_spec.md:4484`).

Not guaranteed: exclusivity. Facts about storage survive a write only if
nothing that may reach it was written. The language supplies what the
bounds-check analysis uses instead (§10.5, `docs/goose_spec.md:4475-4501`):

- *Monotonicity in the type*: a grow-only array shrinks only at a `pop`,
  `pop_n`, `resize` or `clear` on the array itself, so a bound established
  before a `push` holds after it.
- *Roots*: a call cannot invalidate a length the callee has no path to,
  since storage is reachable only through a global, a capture, or an
  explicit `&`.
- *Types*: a write through a reference leaves storage of other types as it
  was.

The analysis implements this with generations (`src/bce.h:17-27`): "a kill
merely opens a new generation and existing facts stay true about the
pinned old value", with bridging facts for growth (old ≤ new), shrinks
(new ≤ old) and monotone variables; `+=` shifts facts in place where it
cannot wrap (`:33`, `ShiftCore`, `:2453`); calls kill only what their
effect summaries (a fixpoint over the call graph) name (`:85-97`).

Threads never share mutable memory (§11.2, `docs/goose_spec.md:4663`).

**An open question for the compiler, not pursued here.** The bounds-check
analysis treats references in distinct parameter root classes as distinct
storage (`src/bce.h:78`, `:457`). docs/noalias.md case 3 shows two exact
classes of one specialization that view one global (`viaglobal(g)` calling
`addto(x[1..], g[..7])`); whether the analysis can keep a length fact
across a push through one such class while reading the other is worth a
test.

### 1.7 What this decides for the model

- **Strong updates on locations, not a read-only discipline.** Goose writes
  storage destructively and lets writable references alias (§9.1), so the
  model has a store updated in place, and every alias sees a write. A
  read-only or ownership discipline would reject `addto(a[1..], a[..7])`,
  which Goose accepts.
- **Refinements are about the current values of what variables denote**,
  because references are transparent (§3.8): a refinement on a reference
  variable is about its pointee now.
- **A write keeps a fact only where Goose's rules say it may**: when the
  written storage is provably not what the fact is about (distinct roots,
  distinct types), or when the fact is monotone and the write only grows
  (a `push`). Otherwise the fact stays true of the old value, as the
  compiler's generations have it, and says nothing about the new one.
- Parameters are `let` bindings; a reference parameter's pointee may be
  written, the parameter not rebound.
