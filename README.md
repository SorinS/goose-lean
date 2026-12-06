# goose-lean: Goose formalized in Lean 4

This is the mechanized metatheory behind refinement types for Goose: level 2
of the assurance levels in [goose-spring's spec](https://github.com/SorinS/goose-spring/blob/main/specs/spring.md) §9, whose §8 sets out the
refinement types themselves. It is a Lake project with no dependencies: no
Mathlib, only Lean core. The toolchain is pinned in `lean-toolchain`.

The template is λ_RF from Jhala and Vazou, "Refinement Types: A Tutorial"
(`docs/2010.07763v1.pdf`). The calculus here is called λG.

## Building

```sh
lake build
```

With elan installed, Lake fetches the pinned toolchain on first use. The
build must finish with no errors and no `sorry` warnings. No file uses
`sorry`, `admit`, `axiom` or `native_decide`. `#print axioms` on the
metatheorems (`soundness`, `progEnv_sat`, `program_soundness`, `erasure`,
`erased_soundness`, and their cast-free forms) and on the bounds-check
certificate checker's (`chain_sound`, `Check.sound`, `index_typed_of_cert`,
`cast_sub_of_cert`, `cast_as_ann_of_cert`) reports only `propext` and
`Quot.sound`. The examples also use `Classical.choice`, through `omega` and
`simp`.

`lake build` also builds `bcecheck`, which checks the bounds-check
certificates the goose compiler writes:

```sh
goose --check --bce-cert prog.cert prog.goose   # a compiler with --bce-cert
.lake/build/bin/bcecheck prog.cert              # -v lists every record
```

## What is modelled

| File | Contents |
|---|---|
| `Goose/Core/Syntax.lean` | base types (with slices), values, the refinement logic (with the measure `len`), refinement types, expressions, function definitions, programs, contexts |
| `Goose/Core/Semantics.lean` | the denotation of predicates into Lean `Prop`s and their decidability, the checked big-step evaluator, function environments |
| `Goose/Core/Typing.lean` | atoms, semantic validity and subtyping, the typing judgement `HasType`, well-typed programs `ProgOK` |
| `Goose/Core/Soundness.lean` | frame, substitution and call lemmas, then type soundness |
| `Goose/Core/Erasure.lean` | the erased language, `erase`, and the erasure theorems |
| `Goose/Examples.lean` | the tutorial's page-7 VCs, then the same program over a real slice; `guard`; functions; index types and casts; all checked |
| `Goose/BCE/Cert.lean` | bounds-check certificates in λG's logic, the checker `Check.ok`, and its soundness |
| `Goose/BCE/Parse.lean` | reading the compiler's certificate file |
| `Goose/BCE/Examples.lean` | three certificates checked by `decide`, and the typings they give |
| `BceCheck.lean` | `bcecheck`, the per-build checker |
| `docs/bce-certificates.md` | the certificate format, what is checked, what is trusted, results |

### λG

- **Base types:** `int`, which is the mathematical integers (the spec's §8,
  option (a)), `bool`, and `[]int`, slices of integers (`BaseTy.slice`). A
  slice value is its list of elements (`Val.slice : List Int → Val`).
- **Refinement types:** `{ν : B | p}`, the structure `RType`. The value
  variable `ν` has its own constructors (`ITerm.vv`, `Pred.bvv`), so a type
  binds nothing and needs no substitution.
- **Predicates:** linear integer arithmetic and booleans, with `len` as an
  uninterpreted measure on slices (QF-UFLIA, as in the tutorial). `ITerm`
  has constants, variables, `ν`, `+`, `-`, multiplication by a constant,
  `len x` for a slice variable `x`, and `len ν`.
  `Pred` has `true`, `false`, boolean variables, `=`, `<`, `≤`, `∧`, `∨` and
  `¬`, with derived `↔`, `≥` and `>`. `Pred.denote ρ v p` is a Lean `Prop`,
  and `Pred.decDenote` decides it.
- **Expressions:** these are in A-normal form, as in λ_RF. An atom is a
  variable or a literal. The forms are `atom`, `binop` (`+ - * /`, `= < ≤`),
  `let`, `if`, `guard c else e; rest`, the ascription `e : T`, `call` of
  a top-level function, the slice operations `len a` and `a[i]`, and the
  checked cast `a as T`.
  Slices are read-only and enter a program only through variables and
  parameters: there are no slice literals, and nothing builds or updates a
  slice.
- **Functions:** first-order and non-recursive. A program is a list of
  definitions, newest first. Each function has a refined signature
  `fn f(x₁: T₁, …, xₙ: Tₙ) -> T`, in which `Tᵢ` and `T` may mention the
  parameters, and it may call only the functions defined before it.
- **Contexts:** `Γ` is a list of bindings `x : T` and path conditions `p`.
  `Ctx.holds ρ Γ` (written `ρ ⊨ Γ`) says that every entry is true in `ρ`.
- **Semantics:** a total big-step evaluator, `Expr.eval φ ρ e : Res`. An
  outcome is a value (`.val v`), an abort (`.abort`), or going wrong
  (`.wrong`). A program aborts only at a failed checked cast `a as T`: a
  defined outcome, which the program asked for. It goes wrong on a
  primitive applied to the wrong kind of value, division by zero, an index
  out of bounds (`i < 0` or `len a ≤ i`), an unknown function, a wrong
  arity, and a failed annotation check. It is the *checked* semantics: an
  ascription and each function's parameter and result refinements are
  tested at run time. `UExpr.eval`, on erased terms, tests no annotation,
  but it keeps the casts. Like division by zero, an out-of-bounds index is
  a trap in both languages (`Val.index` is shared), not an annotation, so
  erasure keeps it.

### Typing (`HasType Δ Γ e T`, read Δ; Γ ⊢ e : T)

The rules are declarative, with subsumption, as in λ_RF. `Δ` holds the
function signatures.

- Atoms are *selfified*: `x : {ν:int | ν = x}`, or `{ν:bool | ν ↔ x}`. The
  logic has no equality on slices, so a slice is selfified through its
  measure: `x : {ν:[]int | len ν = len x}`.
- Primitives give exact refinements, such as `x + y : {ν | ν = x + y}`
  and `x < y : {ν:bool | ν ↔ x < y}`. Division carries the obligation
  `Γ ⊨ b ≠ 0`.
- `len a : {ν:int | ν = len a}`. Indexing carries the obligation
  `Γ ⊨ 0 ≤ i ∧ i < len a` (`inBounds a i`), and `a[i]` has type `int`: the
  logic says nothing about a slice's elements.
- Goose's index type `u32 in a` is `RType.idx a`, the refinement
  `{ν:int | 0 ≤ ν ∧ ν < len a}`. Its conversion to `int` is subsumption
  (`RType.idx_sub`), and `HasType.index_idx` is the derived rule: a
  variable of type `u32 in a` indexes `a` with no further obligation.
- The checked cast `a as T` has type `T`, with no obligation: it is tested
  at run time. It casts only the refinement (`a` must have `T`'s base
  type).
- `let x = e₁; e₂`: `x` is fresh for `Γ` and does not occur in `e₁`'s
  type or in the result type.
- `if c` types its branches under the path conditions `c` and `¬c`.
- `guard c else { eElse }; rest` types `rest` under `c` and `eElse` under
  `¬c`. The else branch leaves the block, so its value is the block's
  value. With no statements or `return` in phase 1, "leaving" means exactly
  that, and the rule has the same shape as `if`. The point it pins down is
  that the continuation, the rest of the block, is checked under the path
  condition.
- Subtyping: `Sub Γ {ν:B|p} {ν:B|q}` holds iff `⟦Γ⟧ ∧ p ⇒ q` is valid,
  that is, true in every environment satisfying `Γ`. `Valid Γ p` is the
  closed form.
- A call `f(a⃗)` checks each argument against its parameter type with the
  parameters replaced by the arguments (`Tᵢ[x⃗ := a⃗]`). Its type is
  `T[x⃗ := a⃗]`. A measure is substituted with its argument: `len x` becomes
  `len a` when `a` is a variable.

### Design choices

- **Semantic validity as the oracle.** Validity is defined by quantifying
  over environments, not by a call to a solver. So Lean's own logic plays
  the SMT solver's part, and the metatheory holds for any sound decision
  procedure. In the examples, `omega` discharges the QF-LIA verification
  conditions with kernel-checked proofs.
- **Mathematical integers.** This is the spec's §8, option (a). Programs
  compute on `Int`, which never overflows. Each signed operation's
  obligation that its result fits its width is left to phase 2. So `u32 in
  a` has no upper bound of its own yet: `len a` bounds it.
- **Aborts are an outcome, not an error.** Soundness rules out going wrong,
  not aborting, so a cast is the one way a well-typed program may stop
  early. Programs without casts (`Expr.castFree`, `Program.castFree`, a
  syntactic check) keep the stronger guarantee that they evaluate to a
  value.
- **A big-step total evaluator, and soundness stated as semantic typing,**
  not progress and preservation. Phase 1 has no recursion, so every
  program terminates. "Evaluates to `.val v` with `v ∈ ⟦T⟧`, or aborts"
  (`Res.inTy`) then already rules out stuck states and failed checks. Over a small-step semantics,
  progress and preservation would say the same thing in more pieces. They
  become worth having once loops or recursion arrive.
- **A semantic function environment.** `progEnv` builds, function by
  function, what each function computes (`List Val → Res`). That
  makes evaluation total without fuel, and it means `FSat` can state
  "this function meets its signature" directly.
- **Call-site substitution sends non-parameters to `0`,** as the callee's
  starting environment does. So the caller's view of a signature and the
  callee's coincide by definition (`substOf_eval`), and signatures need no
  well-scopedness side condition.
- **`len` is uninterpreted in the logic, interpreted in the semantics.**
  The logic has `len` only as a function symbol on slice variables and
  `ν`. Its denotation is the slice's length, and `len` of anything that is
  not a slice is `0`. Since validity is semantic, a VC may use what the
  denotation makes true of every slice, notably `0 ≤ len a`. An SMT-based
  checker that keeps `len` uninterpreted would need that as an axiom of the
  measure (phase 2, item 8). To `omega`, `len a` is an opaque integer.
- **Slices are `[]int` only, and read-only.** That is enough for indexing as
  a refinement. Slices of other element types, slice construction and
  update wait for later items (update is item 7's references).
- **The logic is unsorted.** A boolean read as an integer is `0`, and an
  integer read as a boolean is `false`. Soundness does not depend on this,
  because every judgement is semantic. Rejecting ill-sorted predicates, and
  predicates or signatures that mention unbound variables, is a
  well-formedness check for the algorithmic checker (phase 2). It is not a
  gap in the metatheory.

## What is proved

The core theorems:

- `soundness` (`Soundness.lean`): if `Δ; Γ ⊢ e : T`, the function
  environment meets `Δ`, and `ρ ⊨ Γ`, then `e` does not go wrong:
  `(e.eval φ ρ).inTy T ρ`. It evaluates to some `v ∈ ⟦T⟧ρ`, so `v` has
  `T`'s base type and satisfies its refinement, or it aborts at a failed
  checked cast. No primitive goes wrong, no division by zero occurs, no
  index is out of bounds, and no check fails.
- `progEnv_sat`: the functions of a well-typed program (`ProgOK`) meet
  their signatures (`FSat`): they return a value of the result type, or
  abort.
- `program_soundness`: the two together.
- `program_soundness_castFree`: in a program with no cast, a well-typed
  expression with no cast evaluates to a value of its type
  (`Expr.eval_ne_abort` and `progEnv_noAbort` show it cannot abort).
- `eval_erase_of_eval` (`Erasure.lean`): with no typing assumption,
  wherever the checked program does not go wrong, the erased program has
  the same outcome: the same value, or an abort at the same cast.
  Annotations can make a program fail a check, but never change what it
  computes.
- `progEnv_refines`: the same, for a program's functions.
- `erasure`: for a well-typed program, the erased and the checked
  evaluation are equal. No check that erasure removes could have failed.
  Erasure removes only proved checks: ascriptions and signatures go, casts
  stay.
- `erased_soundness`: the erased program, the one that is compiled, does
  not go wrong: it evaluates to a value of the refined type, or aborts at
  a cast. `erased_soundness_castFree`: with no cast, it evaluates to a
  value.

The worked examples (`Examples.lean`):

- `vcWeak_invalid` and `vcStrong_valid`: the tutorial's page-7 VCs as plain
  propositions, over an uninterpreted sort of arrays and an uninterpreted
  `length`, as the tutorial states them. With `0 ≤ length x` the VC is
  refuted by `length x = 0`, `i = -1`. With `0 < length x`, `omega` proves
  it.
- `lastIdx_vc_weak_invalid` and `lastIdx_vc_strong_valid`: the same VCs as
  the indexing rule generates them, for the λG program
  `let n = len a; let i = n - 1; a[i]` over a slice `a`.
- `lastIdx_typed`: with `a : {ν:[]int | 0 < len ν}`, the program
  type-checks: `a[i]` is in bounds.
- `lastIdx_rejected`: with `a : {ν:[]int | 0 ≤ len ν}`, no derivation
  exists. The proof applies `soundness` at the empty slice, where the
  checked evaluator goes wrong at `a[-1]`.
- `lastOr_typed`: with `a : []int` unrefined, `guard 0 < len a else { 0 }`
  before the index is enough. Two `example`s run it by `decide` on `[1, 2, 3]`
  and on `[]`.
- `lastIndexDef_typed`, `lastDef_typed` and `sliceProg_ok`:
  `lastIndex(a: {ν:[]int | 0 < len ν}) -> {ν:int | 0 ≤ ν ∧ ν < len a}`
  returns an index into its argument, and `last(b)` indexes `b` with
  `lastIndex(b)`. The call instantiates `len a` to `len b`.
- `last_erased`: the erased `last(s)`, for a non-empty `s`, returns an
  `int` (by `erased_soundness_castFree`). Three `example`s: `last([1, 2, 3]) = 3`; on `[]` the checked
  semantics refuses the call, and the erased program goes wrong at
  `b[-1]`, so the bounds trap is real and only the refinement rules it
  out.
- `guard_decr`: after `let c = 0 < n; guard c else { … }`, `n - 1` has type
  `{ν:int | ν ≥ 0}`.
- `decr_typed`: the whole block, else branch included, has that type.
- `unguarded_decr_rejected`: without the guard, it does not.
- `incDef_typed`, `inc2Def_typed`, `divDef_typed` and `prog_ok`: the
  tutorial's `inc`/`inc2` (its Ex3 and Ex4), and `div(a, b: {ν | ν ≠ 0})`,
  form a well-typed program.
- `safeQuot_typed`: a caller that tests `d == 0` before calling `div(a, d)`
  is well typed.
- `safeQuot_erased`: the erased caller never fails, and returns an `int`.
- Three `example`s run the program by `decide`: `inc2(5) = 5`,
  `div(7, 2) = 3`, and `div(7, 0)` is refused by the checked semantics.
- `getDef_typed`, `atDef_typed` and `idxProg_ok`: `get(a, i: u32 in a)`
  indexes `a[i]` with no obligation beyond its parameter's type, and
  `at(a, n: int)` calls it after `let j = n as u32 in a`, with no
  precondition of its own.
- `at_erased`: the erased `at(s, n)`, for any slice and integer, returns
  an `int` or aborts at the cast; it never indexes out of bounds. Three
  `example`s on `[1, 2, 3]`: `at(s, 1) = 2`, and `at(s, 5)` aborts, in
  the checked and in the erased program alike.

The bounds-check certificates (`Goose/BCE/Cert.lean`,
docs/bce-certificates.md):

- `chain_sound`: a chain of difference constraints `l ≤ b₁ + c₁, …,
  bₖ ≤ r + cₖ` that holds gives `l ≤ r + Σcᵢ`.
- `Check.sound`: if the checker accepts a certificate and its premises are
  valid under `Γ`, the removed check's obligation (`inBounds a i` for an
  index) is valid under `Γ`.
- `index_typed_of_cert`: so `Δ; Γ ⊢ a[i] : int`, the derivation the erasure
  theorems take. `cast_sub_of_cert`: a certified `x as u32 in a` is a
  subtyping, and the cast can be an ascription, which erasure removes
  (`cast_as_ann_of_cert`).
- `forIndex_typed`, `idxIndex_typed` (`Goose/BCE/Examples.lean`): a `for`
  header's certificate types `a[i]` under the header's conditions; an
  index type's certificate has no premises left (`idx_cert_premises`).

## Phase 2

In the suggested order:

1. **Slices with `len`, and in-bounds indexing as a refinement.** Done.
   `len` is an uninterpreted measure in the logic, indexing carries
   `0 ≤ i ∧ i < len a`, and the page-7 example is a real one. Slices are
   `[]int` and read-only for now.
2. **Goose index types `u32 in a`**, as the refinement
   `{x | 0 ≤ x ∧ x < a.len}` with the implicit conversion to the base
   type. Also the checked cast `x as T`, whose run-time check stays after
   erasure. Soundness then allows "aborts at a cast" as an outcome, and
   erasure removes only proved checks. Done. The cast takes an atom and
   casts only the refinement; the `u32` bound waits for item 5.
3. **A per-build checker for bounds-check elimination.** The goose
   compiler reports what it eliminated (`--bce-lines`); it would also emit
   why, as the facts it used. A checker derived from the erasure theorem
   validates every removed check of every build, so that a removed check
   is safe because it is proved, not because the compiler is trusted.
   The derivations are done; the premises are not.
   A compiler patch (`--bce-cert FILE`, in goose-bce.git, branch
   `bce-cert`) writes, for each removed check, its obligation and the chains
   of difference constraints the analysis proved it with, each fact named
   with where it came from. `bcecheck` validates every record with
   `Check.ok`, whose soundness is `Check.sound`, stated in λG
   (`index_typed_of_cert`). Over 399 programs, every one of the 10,424
   removals is accepted (159 of them in unreachable code, certified as
   contradictions). What is checked is the derivation: the analysis's
   arithmetic is no longer trusted. What is not is the premises: that each
   fact (a condition, a `for` header, an assignment, a join, an inferred
   invariant, the aliasing behind each generation) holds where the check
   is. λG discharges `0 ≤ len a` and an index type's bounds; the rest is
   the compiler's premise extraction, trusted today. Relating it to λG's
   typing needs loops, mutation and fixed-width integers (items 5 and 7).
   docs/bce-certificates.md has the details.
4. **Proved optimization hints for the C compiler, starting with `noalias`
   for slices.** Goose's rules on references, slices and resizes imply
   facts C compilers cannot infer (no aliasing; ranges and alignment from
   index types and refinements). Passed to clang as `restrict`/`noalias`,
   `__builtin_assume` or `assume_aligned`, each lets it optimize harder,
   and each is only sound if true: so each gets a Lean theorem (for
   example, "Goose's rules imply these two slices never overlap"). The
   first: `noalias` for slices.
5. **Fixed-width integers and overflow obligations.** Signed operations
   gain the VC `MIN ≤ result ≤ MAX` (option (a)). Unsigned ones use
   wrapping semantics, decided by `bv_decide` (option (b)).
6. **Enums with variant tests** (`s is Rect`) as path conditions, and
   `match` narrowing.
7. **References,** with strong updates or a read-only discipline, the
   largest semantic change. This is where progress and preservation over a
   small-step semantics, with a store, pay off.
8. **The algorithmic checker.** Bidirectional typing that emits VCs as
   syntax, with well-formedness (sorted, well-scoped predicates), a proof
   that it is sound against `HasType`, and VCs discharged by `omega` or
   `decide`.
9. **Goose-Spring's wiring checker (the spec's §5):** single providers, no
   cycles, lifetimes nested, routes covered, auth before handlers. These are
   decided on finite graphs with `decide` and `omega`, which is level 3 for
   the part of Goose-Spring where it pays off; it may live in goose-spring
   and build on this repository.
