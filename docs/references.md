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

**A question for the compiler, tested.** The bounds-check analysis treats
references in distinct parameter root classes as distinct storage
(`src/bce.h:78`, `:457`), and docs/noalias.md case 3 shows two exact classes
of one specialization that view one global (`viaglobal(g)` calling
`addto(x[1..], g[..7])`). [tests/bce-aliasing](../tests/bce-aliasing/README.md)
builds that shape and its relatives (a global array or integer through two
classes, a nested function's enclosing variable, recursion), each shrinking
or writing through one reference and indexing through the other: goose
v2026.5 and master keep every such check (or refuse the program, §7.8), and
the controls show the pass keeps a length fact across element writes only,
never across a possible shrink through another reference. No unsound
removal.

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

## 2. The calculus: λG with a store

Lean files: `Goose/Ref/` (about 4,300 lines). λG itself (`Goose/Core/`) is
unchanged, and so are its theorems: the store layer is built on it.

### 2.1 A layer on λG

λG's expressions stay the pure sublanguage, and are evaluated against the
*view* of a state (`viewEnv σ ρ`): a variable that holds a reference reads
as its pointee's current value, a cell's value, or an array's contents as a
`Val.slice`. That is spec §3.8's transparency. So λG's refinement logic,
`Ctx.holds`, `Valid`, `Sub`, `HasType`, `soundness` and
`eval_erase_of_eval` apply unchanged to views, and the store layer adds the
statements that change them. A `let` of a λG expression is typed by λG's
own `HasType`, its soundness by λG's `soundness`.

### 2.2 Syntax and semantics

- **Store** (`Store := Loc → Option Obj`): locations are the noalias
  model's allocations (`Goose.Noalias.Loc`): global `g`, and slot `s` of
  activation `a`. An object is a cell of a scalar type `B` (its type tag
  never changes) or a grow-only array of integers, `i64[>..]`.
- **Variables** hold a value or a reference (`RVal`). A `var` owns a slot
  of the current activation; a reference variable or reference parameter
  holds another variable's location.
- **Statements** (`Stmt`): `let x = e` (λG, scalar); `var x: B = a` and
  `var x: i64[>..] = []` in a numbered slot; `let x .= g` for a global
  array; `let x .= y` and `var x .= y`; `x .= y` (rebind); `x = a` (write
  the cell `x` refers to); `x[i] = a`; `x.push(a)`; `let y = x.pop()`; `if`;
  `while e { body }` with an invariant; and `let x = f(args)`, each
  argument a value (copied) or a variable whose reference the parameter
  binds. Functions may recurse. A function has a mode per reference
  parameter and one for globals (`keep`, `grow`: elements and `push`,
  `any`), Goose's inferred effect summary written down.
- **Semantics** (`Goose/Ref/Semantics.lean`): a small-step function
  `step : Config → Outcome` over the store, the next activation number and
  a stack of activations, each with its continuation. Writes are strong
  updates (`Store.set`): every reference to the location sees them. A step
  goes wrong at an index or a `pop` out of bounds (Goose's abort, which the
  bounds-check pass removes where proved), at a value of the wrong kind,
  and, in the checked semantics (`chk = true`), at a failed annotation: a
  loop invariant at the loop's head, a callee's parameter refinements at
  entry, its result refinement at return. It aborts at a failed cast in a
  λG expression, as λG does. The unchecked semantics (`chk = false`) tests
  no annotation and evaluates λG's erased expressions (the release build).

### 2.3 Typing: generations as ghosts

`STy Δ₀ P d Ψ Γ s Ψ' Γ'`: in function `d`, `s` takes kinds and roots `Ψ`
and a refinement context `Γ` (about current views) to `Ψ'` and `Γ'`.

- **Mutation opens a generation.** A statement that may change a
  variable's view renames the variable, in `Γ`, to a fresh ghost
  (`Ctx.rename`): what `Γ` said of it is now said of the old value. Then
  the rule adds what it knows of the new one: `x = a` for an assignment;
  `len x = len x₀ + 1` and `len z₀ ≤ len z` for every renamed array after a
  `push`; the reverse after a `pop`; `len z₀ ≤ len z` after a call that only
  grows. Ghosts are never bound at run time: the state typing quantifies
  them existentially (`Holds`). This is the bounds-check analysis's design
  (`src/bce.h:17-27`), made a typing rule.
- **Which variables a write may affect** follows Goose's guarantees: a
  write through `x` may change `z`'s view unless `z` is of another kind or
  type (a reference reaches only storage of its type, spec §10.5) or every
  root of `z` is apart from every root of `x`. Roots (`Root`): a slot of
  this activation, the storage parameter `k` was given, a global. Apart:
  two different slots; a slot and a parameter (the parameter's storage is
  older); a slot and a global; two different globals. *Not* two parameters,
  nor a parameter and a global: a caller may pass one variable twice, or a
  global (spec §9.1). An element write `x[i] = v` affects no refinement:
  λG's logic sees a slice only through `len`.
- **Roots are flow-sensitive**: `x .= y` gives `x` the roots of `y`, and a
  join (the consequence rule) may only add roots, giving a merged value.
- **Calls** check the arguments against the callee's parameter
  refinements, as λG's calls do, and the callee's modes against the
  caller's (a reference argument rooted at the caller's parameter `k`
  needs mode `k` at least as permissive). Afterwards they rename what the
  callee may have written: what a reference argument of mode other than
  `keep` may share storage with, and, if the callee may write globals, the
  arrays that may be globals. The result refinement is read with the value
  parameters at their old values and the reference parameters at their new
  views. A call site's noalias placement (`site`) is an annotation the rule
  checks against the roots (`site = args.map (placeArg Ψ)`).
- **Loops** carry an invariant over program variables; the body must
  restore it. **Parameters** are `let` bindings: never rebound, never
  shadowed.
- `Valid`, `Sub` and the consequence rule's `CtxLE` are semantic, as in λG.

### 2.4 Strong updates, and why

Goose updates storage in place and lets writable references alias (§1.4),
so the model has strong updates of locations, not a read-only or
ownership discipline: one would reject programs Goose accepts. What makes
refinements survive writes is what Goose's type system does guarantee: a
reference's static roots (per-root specialization, §1.5), types, and the
monotonicity of grow-only arrays (§1.3). Refinements are never about a
location as such, only about what variables denote now; a write that may
reach a variable's storage moves that variable's facts to its ghost.

## 3. What is proved

All in `Goose/Ref/`; `#print axioms` on each theorem below lists at most
`propext` and `Quot.sound`.

**Type soundness** (`Soundness.lean`).

- `step_ok` (**progress and preservation**): a well-typed configuration
  (`ConfOK`) does not go wrong in one checked step, and if it steps, the
  next configuration is well typed. `ConfOK` says: the store is well formed
  (cells typed, future activations' slots empty, globals present); the
  innermost activation's state satisfies a context from which its code is
  typed (`EnvOK`: kinds, roots, the view satisfies `Γ`); every waiting
  caller resumes well typed whatever store its callee may leave within its
  permissions and whatever result in its refinement (`PostOK`); the store
  changed since each activation began only within its permissions
  (`Allowed`), which are within its caller's; and every activation is one
  the noalias model reaches (`Goose.Noalias.Reach`).
- `run_ok`, `soundness_ref`: from a well-typed `main` (no parameters), no
  run of any length goes wrong. `soundness_ref_prog`: with λG's own
  well-typed program for the pure functions (`progEnv_sat`).
- `stmt_step`: the per-statement lemma, by induction on the typing
  derivation; `step_call` and `call_post` are the call and the frame
  argument for it (`call_keep`: a variable the rule did not rename refers
  to storage the callee may not change).

**Erasure** (`Erasure.lean`).

- `step_erase`: with no typing assumption, wherever the checked step does
  not go wrong, the erased step has the same outcome (λG's
  `eval_erase_of_eval`, one step at a time).
- `erasure_ref`, `release_eq_debug_ref`: from a well-typed configuration,
  the erased and the checked runs are equal at every length: no removed
  check could have failed, no signed operation overflows.
- `erased_soundness_ref`, `erased_soundness_ref_prog`: the erased program
  never goes wrong.

**The certificates' mutation kinds** (`Cert.lean`, section 4).

- `valid_rename`: every fact valid before a renaming write is valid after
  it about the ghosts.
- `assign_shift`, `assign_step`, `push_bridge`, `push_upper`, `pop_upper`,
  `call_bridge`, about the contexts the rules give (`shift_rule_ctx`,
  `push_rule_ctx`, `pop_rule_ctx` derive them). `Check.sound_after` is
  `Check.sound` read for such a context.

**noalias** (`Noalias.lean`, section 5).

- `call_faithful`: at a call the rule types, the placement is
  `Goose.Noalias.Faithful`.
- `reach_of_run`: every activation of a run of a well-typed program is
  `Reach`.
- `noalias_of_run`, `restrict_of_run`: the disjointness and `restrict`
  theorems for real runs.

**Examples** (`Examples.lean`): `pushIndex_typed` (`var a = []; a.push(5);
let n = a.len; a[n - 1]` type-checks, and never goes wrong checked or
erased); `aliasPush_untypable` (goosew's unsound removal: the run goes
wrong at the check goosew removed, in both semantics, so no typing exists); `receiver_untypable` (goosew's re-pointed
receiver, likewise). The runs are evaluated by `decide`.

## 4. Bounds-check certificates: what is no longer trusted

docs/bce-certificates.md lists `shift`, `bridge` and `step` as premise
classes that need mutation. Each is now the fact a typing rule states:

| Premise class | Compiler (`src/bce.h`, goosew) | Rule, and theorem |
|---|---|---|
| `shift` | `x += c` moves `x`'s facts in place (`ShiftCore`, keeps the generation) | `let t = x + c; x = t`: `x = t`, `t = x₀ + c`, old facts about `x₀`; `assign_shift` |
| `step` | a counter stepped by one: `old ≤ new ≤ old + 1` | the same, `c = 1`; `assign_step` |
| `bridge` (length) | growth `old ≤ new`, shrink `new ≤ old` (`BumpPlace`); goosew `l:a#t<n> ≤ l:a` | push: `len z₀ ≤ len z`, `len x = len x₀ + 1`; pop: the reverse; `push_bridge`, `push_upper`, `pop_upper` |
| `bridge` (call) | a callee's effects kill only what they name | a call that only grows: `len z₀ ≤ len z`; `call_bridge` |
| `bridge` (monotone variable) | `old ≤ new` across a loop whose writes all increment | no single rule: a loop invariant `x₀ ≤ x`, for a program variable `x₀` bound before the loop, which each `assign_step` restores; no worked example yet |
| `len` (push delta) | `new = old + 1` | push: `len x = len x₀ + 1` |

Each theorem gives the premise as `Valid Γ' e.pred` for the context `Γ'`
the rule gives, whenever the facts it is carried from were valid before,
so `Check.sound` applies with `Γ'` unchanged (`Check.sound_after`); the
checker needed no new kind. **What stays trusted** is narrower: that the
compiler's generations are the rules' ghosts, i.e. the write between two
generations is the one the premise's kind says, and the compiler's kill
set covers what the rule renames (its aliasing analysis: reference
provenance, effect summaries). The arithmetic of carrying a fact across a
write is no longer the compiler's. The other classes (`cond`, `for`,
`check`, `join`, `entry`, `inv`, `term`) are as before.

goosew's two writer rules are rules of the semantics: a push-versioned
length is the push rule's ghost with its bridge; a receiver named before
the arguments (`#pre`) is a reference bound before them (`let p .= r`), and
`receiver_untypable` shows the flat reading is false. `aliasPush_untypable`
is goosew's unsound removal: the derivation goosew used needs `len a ≤ n`
after the push, which no rule gives (`push_upper` carries upper bounds
only).

## 5. noalias: `Faithful` is a theorem

docs/noalias.md's theorems took `Faithful` as a premise: that the
compiler's placement of each pointer argument is true of the run. In the
store semantics:

- the call rule requires the call's placement to be the one its arguments'
  static roots give (`placeArg`: one root, placed there; several,
  `other`; a value, `static` with a placeholder view);
- the state typing says each reference is at one of its roots, and a
  parameter's storage is older than its activation;
- so the placement is faithful (`call_faithful`), every activation of a
  run is reached (`reach_of_run`), and `noalias_of_run` and
  `restrict_of_run` hold of real runs: an accepted parameter's storage is
  no other parameter's, so any views of the two, whatever their offsets
  and lengths, are disjoint, and a body meets C11's `restrict` contract on
  it.

**What remains trusted of the compiler**: that its placement
(`NoteNoaliasArgs`, `classify`) is the one the model's roots give for the
program's translation into the calculus; that a specialization's
`noalias` is the AND over its call sites (`argOK_mono` covers that), and
`MergeSpecs` keeps it only where every copy has it; the body condition
(`NoaliasBodyOk`); and the translation itself, for the parts the model
does not have (below).

## 6. What is not covered

- **Slices as views of store arrays.** The store layer's references are to
  whole objects (a cell, a whole array); a slice `a[lo..hi]` of a store
  array, with its own offset and fixed length, is not modelled. λG's
  read-only slices (`Val.slice`) remain, as views of whole arrays. The
  noalias model's views carry offsets; the theorems above give the roots,
  which is all disjointness needs.
- **References in memory**: no struct fields, no arrays of references, no
  references read back out of containers (so no inexact roots, §9.5), no
  relative references. The store holds only integers and scalars, so the
  store rule (no global holds a reference to a local) holds trivially in
  the model and is assumed of Goose.
- **Shrinks**: `pop` only, allowed anywhere; the rule renames what may
  share storage. Goose's restriction (no live reference *into* the array)
  is stronger; with whole-object references nothing can dangle in the
  model. `resize`, `clear`, `pop_n`, whole-array assignment, grow-shrink
  `[>..<]` and limited arrays are not modelled; index types' "never
  shrunk" is not used.
- **Rebinding** may move a reference to any root (Goose allows only the
  same root or depth); the model merges roots instead.
- **Effects are declared**: per-parameter and global modes are written in
  signatures, where Goose infers them (a fixpoint over the call graph).
- Nested functions, captures, function values, generics, `defer`, `return
  … from`, optionals, results that are references, recursion's special
  store rule (§7.8), and **threads** (Goose's threads share no mutable
  memory, §11.2; the model has one thread).
- The model's `ok` (which parameters noalias accepted) is per call site;
  the compiler's per specialization is their AND, which `argOK_mono`
  covers.
