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
`erased_soundness`) reports only `propext` and `Quot.sound`. The examples
also use `Classical.choice`, through `omega` and `simp`.

## What is modelled

| File | Contents |
|---|---|
| `Goose/Core/Syntax.lean` | base types, values, the refinement logic, refinement types, expressions, function definitions, programs, contexts |
| `Goose/Core/Semantics.lean` | the denotation of predicates into Lean `Prop`s and their decidability, the checked big-step evaluator, function environments |
| `Goose/Core/Typing.lean` | atoms, semantic validity and subtyping, the typing judgement `HasType`, well-typed programs `ProgOK` |
| `Goose/Core/Soundness.lean` | frame, substitution and call lemmas, then type soundness |
| `Goose/Core/Erasure.lean` | the erased language, `erase`, and the erasure theorems |
| `Goose/Examples.lean` | the tutorial's page-7 VCs, `guard`, and functions, all checked |

### λG

- **Base types:** `int`, which is the mathematical integers (the spec's §8,
  option (a)), and `bool`.
- **Refinement types:** `{ν : B | p}`, the structure `RType`. The value
  variable `ν` has its own constructors (`ITerm.vv`, `Pred.bvv`), so a type
  binds nothing and needs no substitution.
- **Predicates:** linear integer arithmetic and booleans. `ITerm` has
  constants, variables, `ν`, `+`, `-` and multiplication by a constant.
  `Pred` has `true`, `false`, boolean variables, `=`, `<`, `≤`, `∧`, `∨` and
  `¬`, with derived `↔`, `≥` and `>`. `Pred.denote ρ v p` is a Lean `Prop`,
  and `Pred.decDenote` decides it.
- **Expressions:** these are in A-normal form, as in λ_RF. An atom is a
  variable or a literal. The forms are `atom`, `binop` (`+ - * /`, `= < ≤`),
  `let`, `if`, `guard c else e; rest`, the ascription `e : T`, and `call` of
  a top-level function.
- **Functions:** first-order and non-recursive. A program is a list of
  definitions, newest first. Each function has a refined signature
  `fn f(x₁: T₁, …, xₙ: Tₙ) -> T`, in which `Tᵢ` and `T` may mention the
  parameters, and it may call only the functions defined before it.
- **Contexts:** `Γ` is a list of bindings `x : T` and path conditions `p`.
  `Ctx.holds ρ Γ` (written `ρ ⊨ Γ`) says that every entry is true in `ρ`.
- **Semantics:** a total big-step evaluator, `Expr.eval φ ρ e : Option Val`,
  where `none` means the evaluation went wrong. That covers a primitive
  applied to the wrong kind of value, division by zero, an unknown function,
  a wrong arity, and a failed annotation check. It is the *checked*
  semantics: an ascription and each function's parameter and result
  refinements are tested at run time. `UExpr.eval`, on erased terms, tests
  nothing.

### Typing (`HasType Δ Γ e T`, read Δ; Γ ⊢ e : T)

The rules are declarative, with subsumption, as in λ_RF. `Δ` holds the
function signatures.

- Atoms are *selfified*: `x : {ν:int | ν = x}`, or `{ν:bool | ν ↔ x}`.
- Primitives give exact refinements, such as `x + y : {ν | ν = x + y}`
  and `x < y : {ν:bool | ν ↔ x < y}`. Division carries the obligation
  `Γ ⊨ b ≠ 0`.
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
  `T[x⃗ := a⃗]`.

### Design choices

- **Semantic validity as the oracle.** Validity is defined by quantifying
  over environments, not by a call to a solver. So Lean's own logic plays
  the SMT solver's part, and the metatheory holds for any sound decision
  procedure. In the examples, `omega` discharges the QF-LIA verification
  conditions with kernel-checked proofs.
- **Mathematical integers.** This is the spec's §8, option (a). Programs
  compute on `Int`, which never overflows. Each signed operation's
  obligation that its result fits its width is left to phase 2.
- **A big-step total evaluator, and soundness stated as semantic typing,**
  not progress and preservation. Phase 1 has no recursion, so every
  program terminates. "Evaluates to `some v` with `v ∈ ⟦T⟧`" then already
  rules out stuck states and failed checks. Over a small-step semantics,
  progress and preservation would say the same thing in more pieces. They
  become worth having once loops or recursion arrive.
- **A semantic function environment.** `progEnv` builds, function by
  function, what each function computes (`List Val → Option Val`). That
  makes evaluation total without fuel, and it means `FSat` can state
  "this function meets its signature" directly.
- **Call-site substitution sends non-parameters to `0`,** as the callee's
  starting environment does. So the caller's view of a signature and the
  callee's coincide by definition (`substOf_eval`), and signatures need no
  well-scopedness side condition.
- **The logic is unsorted.** A boolean read as an integer is `0`, and an
  integer read as a boolean is `false`. Soundness does not depend on this,
  because every judgement is semantic. Rejecting ill-sorted predicates, and
  predicates or signatures that mention unbound variables, is a
  well-formedness check for the algorithmic checker (phase 2). It is not a
  gap in the metatheory.

## What is proved

The core theorems:

- `soundness` (`Soundness.lean`): if `Δ; Γ ⊢ e : T`, the function
  environment meets `Δ`, and `ρ ⊨ Γ`, then `e` evaluates to some `v` with
  `v ∈ ⟦T⟧ρ`. So `v` has `T`'s base type and satisfies its refinement, and
  no primitive goes wrong, no division by zero occurs, and no check fails.
- `progEnv_sat`: the functions of a well-typed program (`ProgOK`) meet
  their signatures (`FSat`).
- `program_soundness`: the two together.
- `eval_erase_of_eval` (`Erasure.lean`): with no typing assumption,
  wherever the checked program returns a value, the erased program returns
  the same value. Annotations can make a program fail a check, but never
  change what it computes.
- `progEnv_refines`: the same, for a program's functions.
- `erasure`: for a well-typed program, the erased and the checked
  evaluation are equal. No check that erasure removes could have failed.
- `erased_soundness`: the erased program, the one that is compiled,
  evaluates to a value of the refined type.

The worked examples (`Examples.lean`):

- `vcWeak_invalid` and `vcStrong_valid`: the tutorial's page-7 VCs as plain
  propositions. With `0 ≤ len` the VC is refuted by `len = 0`, `i = -1`.
  With `0 < len`, `omega` proves it. Slices are phase 2, so `len` is an
  integer variable.
- `lastIdx_vc_weak_invalid` and `lastIdx_vc_strong_valid`: the same VCs as
  the subtyping judgement generates them, for
  `let n = len; let i = n - 1; (i : {ν | 0 ≤ ν ∧ ν < len})`.
- `lastIdx_typed`: with `len : {ν | 0 < ν}`, the program type-checks.
- `lastIdx_rejected`: with `len : {ν | 0 ≤ ν}`, no derivation exists. The
  proof applies `soundness` at `len = 0`.
- `guard_decr`: after `let c = 0 < n; guard c else { … }`, `n - 1` has type
  `{ν:int | ν ≥ 0}`.
- `decr_typed`: the whole block, else branch included, has that type.
- `unguarded_decr_rejected`: without the guard, it does not.
- `incDef_typed`, `inc2Def_typed`, `divDef_typed` and `prog_ok`: the
  tutorial's `inc`/`inc2` (its Ex3 and Ex4), and `div(a, b: {ν | ν ≠ 0})`,
  form a well-typed program.
- `safeQuot_typed`: a caller that tests `d == 0` before calling `div(a, d)`
  is well typed.
- `safeQuot_erased`: the erased caller never fails.
- Three `example`s run the program by `decide`: `inc2(5) = 5`,
  `div(7, 2) = 3`, and `div(7, 0)` is refused by the checked semantics.

## Phase 2

In the suggested order:

1. **Slices with `len`, and in-bounds indexing as a refinement.** `len`
   becomes an uninterpreted measure in the logic, and indexing carries
   `0 ≤ i ∧ i < len a`, which turns the page-7 example into a real one.
2. **Goose index types `u32 in a`**, as the refinement
   `{x | 0 ≤ x ∧ x < a.len}` with the implicit conversion to the base
   type. Also the checked cast `x as T`, whose run-time check stays after
   erasure. Soundness then allows "aborts at a cast" as an outcome, and
   erasure removes only proved checks.
3. **Fixed-width integers and overflow obligations.** Signed operations
   gain the VC `MIN ≤ result ≤ MAX` (option (a)). Unsigned ones use
   wrapping semantics, decided by `bv_decide` (option (b)).
4. **Enums with variant tests** (`s is Rect`) as path conditions, and
   `match` narrowing.
5. **References,** with strong updates or a read-only discipline, the
   largest semantic change. This is where progress and preservation over a
   small-step semantics, with a store, pay off.
6. **The algorithmic checker.** Bidirectional typing that emits VCs as
   syntax, with well-formedness (sorted, well-scoped predicates), a proof
   that it is sound against `HasType`, and VCs discharged by `omega` or
   `decide`.
7. **Goose-Spring's wiring checker (the spec's §5):** single providers, no
   cycles, lifetimes nested, routes covered, auth before handlers. These are
   decided on finite graphs with `decide` and `omega`, which is level 3 for
   the part of Goose-Spring where it pays off; it may live in goose-spring
   and build on this repository.

Item 1 also removes phase 1's one simplification of the tutorial's example,
modelling `len` as a plain integer.
