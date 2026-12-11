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
build must finish with no errors and no warnings. No file uses
`sorry`, `admit`, `axiom` or `native_decide`. `#print axioms` on the
metatheorems (`soundness`, `progEnv_sat`, `program_soundness`,
`eval_erase_of_eval`, `progEnv_refines`, `erasure`, `erased_soundness`,
`release_eq_debug`, and the cast-free forms) and on the bounds-check
certificate checker's (`chain_sound`, `Check.sound`, `index_typed_of_cert`,
`cast_sub_of_cert`, `cast_as_ann_of_cert`) and the `noalias` theorems
(`disjoint_of_reach`, `call_inv`, `exclusive`, `restrict_contract`,
`restrict_contract_reach`) and of λG with a store (`step_ok`, `run_ok`,
`soundness_ref`, `soundness_ref_prog`, `step_erase`, `erasure_ref`,
`release_eq_debug_ref`, `erased_soundness_ref`, `erased_soundness_ref_prog`,
`call_faithful`, `reach_of_run`, `noalias_of_run`, `restrict_of_run`,
`valid_rename`, `assign_shift`, `assign_step`, `push_bridge`, `push_upper`,
`pop_upper`, `call_bridge`, `shift_rule_ctx`, `push_rule_ctx`, `pop_rule_ctx`)
reports only `propext` and `Quot.sound`. The
examples also use `Classical.choice`, through `omega` and `simp`. (The
library's `Decidable` instance for membership in a list of strings goes
through `Classical.choice`; the store layer decides it with `memDec`.)

`bv_decide` is used in examples only: one declaration invokes it,
`bvOddMul` in `Goose/FixedWidth.lean`, and two more depend on it,
`oddMul_vc` and `oddMul_typed`. On this toolchain (v4.36.0) `#print axioms`
on them lists a per-proof auxiliary axiom,
`Goose.FixedWidth.bvOddMul._native.bv_decide.ax_1_5`, rather than
`Lean.ofReduceBool`; it is how the result of the compiled LRAT proof
checker is trusted. No metatheorem depends on it.

`lake build` also builds `bcecheck`, which checks the bounds-check
certificates the goose compiler writes:

```sh
goose --check --bce-cert prog.cert prog.goose   # a compiler with --bce-cert
.lake/build/bin/bcecheck prog.cert              # -v lists every record
```

### goosew, a second Goose compiler

`third_party/goosew` is goose-to-wasm's compiler
([mewhhaha/goose-to-wasm](https://github.com/mewhhaha/goose-to-wasm),
Apache-2.0): about 82,000 lines of Goose that compile Goose to WebAssembly
or to C, independently of upstream goose. It is here as a second
implementation of the language to check the formalization's claims
against: its bounds-check removals, as certificates `bcecheck` can judge,
and programs on which the two compilers disagree, with the semantics as
referee. Upstream goose builds it:

```sh
scripts/build-goosew.sh                       # bin/goosew, 5 to 6 min
bin/goosew --check prog.goose                 # check only
bin/goosew prog.goose --target c -O2 -o prog.c
bin/goosew prog.goose --target c -O2 -o prog.c --run   # builds and runs prog.c.bin
```

[docs/goosew.md](docs/goosew.md) is a how-to for getting assembly from Goose
through goosew, by C and clang or by WebAssembly (libraries for a C host,
locating a function's code, upstream goose for comparison), and says what of
that chain is proved, checked per build or trusted, with routes to verified
assembly (CompCert, translation validation, SAW proofs of the generated code,
a proved Goose-to-Wasm translation); `examples/goosew/check.sh` reruns its
commands.

With the `--bce-cert` patch applied (docs/goosew-certificates.md; made on
the commit vendored before, 63e69002, and not yet rebased onto this one),
goosew writes bounds-check certificates `bcecheck` judges:

```sh
goosew prog.goose --target c -O2 -o prog.c --bce-cert prog.cert
.lake/build/bin/bcecheck prog.cert
```

[third_party/goosew/VENDORED.md](third_party/goosew/VENDORED.md) says
which commit it is, what was copied and our changes: a sidecar for the
macOS build, and one patch of ours on top (clang vectorizes loops over
slices and arrays from its C; docs/goosew.md 3.4), which
`scripts/vendor-goosew.sh` re-applies when it refreshes the copy.

## What is modelled

| File | Contents |
|---|---|
| `Goose/Core/Syntax.lean` | base types (with slices), values, the refinement logic (with the measure `len`), refinement types, expressions, function definitions, programs, contexts |
| `Goose/Core/Semantics.lean` | the denotation of predicates into Lean `Prop`s and their decidability, the checked big-step evaluator, function environments |
| `Goose/Core/Typing.lean` | atoms, semantic validity and subtyping, the typing judgement `HasType`, well-typed programs `ProgOK` |
| `Goose/Core/Soundness.lean` | frame, substitution and call lemmas, then type soundness |
| `Goose/Core/Erasure.lean` | the erased language, `erase`, and the erasure theorems |
| `Goose/Examples.lean` | the tutorial's page-7 VCs, then the same program over a real slice; `guard`; functions; index types and casts; all checked |
| `Goose/FixedWidth.lean` | fixed-width integers: a signed sum typed only with a precondition, the two builds, unsigned wrap-around, `bv_decide` on a nonlinear VC, the upper bound of `u32 in a` |
| `Goose/BCE/Cert.lean` | bounds-check certificates in λG's logic, the checker `Check.ok`, and its soundness |
| `Goose/BCE/Parse.lean` | reading the compiler's certificate file |
| `Goose/BCE/Examples.lean` | three certificates checked by `decide`, and the typings they give |
| `BceCheck.lean` | `bcecheck`, the per-build checker |
| `Goose/Noalias/Model.lean` | allocations and slice views, the compiler's root-class rule for `restrict`, the frame invariant, disjointness |
| `Goose/Noalias/Restrict.lean` | a kernel language with an access trace, C11's `restrict` contract, and that it holds |
| `Goose/Noalias/Examples.lean` | the rule on real call sites, and the overlapping call a vectorizer would get wrong |
| `docs/bce-certificates.md` | the certificate format, what is checked, what is trusted, results |
| `docs/noalias.md` | which slice parameters may be `restrict`, the theorems, what is trusted, the compiler patch |
| `Goose/Ref/Syntax.lean`, `Semantics.lean` | λG with a store: locations, cells and grow-only arrays, references, statements, calls; the small-step semantics, checked and erased |
| `Goose/Ref/Typing.lean` | the flow-sensitive typing: kinds and roots, mutation as renaming to ghosts, bridges, modes, calls, loops |
| `Goose/Ref/Rename.lean`, `State.lean` | congruence, the renaming lemma; the state typing (`EnvOK`, `ConfOK`), permissions |
| `Goose/Ref/Preserve.lean`, `Write.lean`, `Call.lean` | one step of each statement: the writes, and calls with the frame argument |
| `Goose/Ref/Soundness.lean`, `Erasure.lean` | progress and preservation, soundness for runs; erasure |
| `Goose/Ref/Noalias.lean`, `Cert.lean` | `Faithful` as a theorem, noalias for real runs; the certificates' `shift`, `bridge`, `step` premises |
| `Goose/Ref/Examples.lean` | a bound across a push; goosew's unsound removal and re-pointed receiver, untypable |
| `docs/references.md` | Goose's rules on references and mutation, with evidence; the calculus; what is proved and what is not |

### λG

- **Base types:** `int`, the unbounded integers; Goose's fixed-width
  integers `i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`
  (`BaseTy.word k`, with `k : IntTy`); `bool`; and `[]int`, slices of
  integers (`BaseTy.slice`). An integer value is a mathematical integer in
  every type (`Val.int : Int → Val`); a fixed-width type's range is part of
  what the type means: `v ∈ ⟦{ν:k | p}⟧` requires `k.min ≤ v ≤ k.max`
  (`Val.hasTy`). So `x : u32` puts `0 ≤ x ≤ 2^32 - 1` into every VC, with no
  extra hypothesis. `int` stays as the type of `len` and of phase 1's
  programs: Goose has no unbounded integers, but the model's slices have
  no maximum length, so `len a` has no width. A slice value is its list of
  elements (`Val.slice : List Int → Val`).
- **Refinement types:** `{ν : B | p}`, the structure `RType`. The value
  variable `ν` has its own constructors (`ITerm.vv`, `Pred.bvv`), so a type
  binds nothing and needs no substitution.
- **Predicates:** linear integer arithmetic with `mod` by a constant, one
  nonlinear term (`mul`), and booleans, with `len` as an uninterpreted
  measure on slices (QF-UFLIA, as in the tutorial, without `mul`). `ITerm`
  has constants, variables, `ν`, `+`, `-`, multiplication by a constant,
  `t mod m` for a constant `m` (`modc`: unsigned wrap-around is `mod 2^n`),
  the product of two terms (`mul`, which only a fixed-width product of two
  variables produces; VCs with it are outside linear arithmetic), `len x`
  for a slice variable `x`, and `len ν`.
  `Pred` has `true`, `false`, boolean variables, `=`, `<`, `≤`, `∧`, `∨` and
  `¬`, with derived `↔`, `≥` and `>`. `Pred.denote ρ v p` is a Lean `Prop`,
  and `Pred.decDenote` decides it.
- **Expressions:** these are in A-normal form, as in λ_RF. An atom is a
  variable or a literal. The forms are `atom`, `binop` (`+ - * /`, `= < ≤`
  on `int`), `wbinop k` (the same on the fixed-width type `k`), `let`, `if`, `guard c else e; rest`, the ascription `e : T`, `call` of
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
  out of bounds (`i < 0` or `len a ≤ i`), a signed fixed-width result out
  of range (signed overflow, and `MIN / -1`), an unknown function, a wrong
  arity, and a failed annotation check. It is the *checked* semantics: an
  ascription and each function's parameter and result refinements are
  tested at run time. `UExpr.eval`, on erased terms, tests no annotation,
  but it keeps the casts. Like division by zero, an out-of-bounds index is
  a trap in both languages (`Val.index` is shared), not an annotation, so
  erasure keeps it.
- **Fixed-width arithmetic** follows Goose's reference ("Overflow"):
  unsigned `+ - *` wrap modulo `2^n` in every build; signed overflow aborts
  in a debug build and wraps in a release build; division by zero and
  `MIN / -1` abort in every build (λG models the last at every signed
  width; no theorem depends on it, since typing rules it out). The checked
  semantics is the debug build: a signed result out of range goes wrong.
  The erased semantics is the release build: it wraps (`IntTy.fit`,
  `IntTy.wrap`). Division truncates toward zero (`Int.tdiv`).

### Typing (`HasType Δ Γ e T`, read Δ; Γ ⊢ e : T)

The rules are declarative, with subsumption, as in λ_RF. `Δ` holds the
function signatures.

- Atoms are *selfified*: `x : {ν:int | ν = x}`, or `{ν:bool | ν ↔ x}`. The
  logic has no equality on slices, so a slice is selfified through its
  measure: `x : {ν:[]int | len ν = len x}`.
- Primitives give exact refinements, such as `x + y : {ν | ν = x + y}`
  and `x < y : {ν:bool | ν ↔ x < y}`. Division carries the obligation
  `Γ ⊨ b ≠ 0`.
- Fixed-width primitives (`HasType.wbinop`) take two operands of the same
  type `k` and follow the spec's §8. **Signed** (option (a)): `x + y`,
  `x - y` and `x * y` carry the obligation `Γ ⊨ MIN ≤ r ≤ MAX` for the
  exact result `r`, and their type is exact, `{ν:k | ν = x + y}`. Division
  carries `b ≠ 0 ∧ ¬(a = MIN ∧ b = -1)`. A program then type-checks only
  where no signed operation overflows. **Unsigned** (option (b)): no
  obligation but `b ≠ 0` for division; the result is the wrapped value,
  `{ν:k | ν = (x + y) mod 2^n}`, so refinements mean what the machine
  computes. A product with a literal stays linear (`mulc`); a product of
  two variables is `mul`. A literal has every fixed-width type whose range
  it is in (`AtomTy.word`).
- `len a : {ν:int | ν = len a}`. Indexing carries the obligation
  `Γ ⊨ 0 ≤ i ∧ i < len a` (`inBounds a i`), the index may have any integer
  type, and `a[i]` has type `int`: the logic says nothing about a slice's
  elements.
- Goose's index type `u32 in a` is `RType.idx a`, the refinement
  `{ν:u32 | 0 ≤ ν ∧ ν < len a}`. Its base type gives it the upper bound
  `ν < 2^32` as well. Its conversion to its plain type `u32` is subsumption
  (`RType.idx_sub`), and `HasType.index_idx` is the derived rule: a
  variable of type `u32 in a` indexes `a` with no further obligation.
- The checked cast `a as T` has type `T`, with no obligation: it is tested
  at run time. It casts the refinement and, between integer types, the
  range: `a` must have `T`'s base type or both must be integer types. The
  test is `v ∈ ⟦T⟧`, range included, so `n as u32 in a` checks
  `0 ≤ n < len a` and `n < 2^32`.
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
- **Fixed-width integers as ranges of `Int`.** An integer value is an
  `Int` in every type, and the type carries the width and signedness
  (`BaseTy.word k`); its range is part of the type's meaning. This keeps
  the logic over `Int`, so VCs stay QF-LIA (with `mod` by constants) and
  `omega` decides them; a cast between integer types is a range test, not
  a change of representation; and the operation, not the value, knows its
  width (`wbinop k`), as in an elaborated Goose AST. Signed arithmetic is
  the spec's §8 option (a): mathematical results with an obligation, so
  a well-typed program has no signed overflow. Unsigned arithmetic is
  option (b), modelled as `mod 2^n` on `Int`, which is what `BitVec n`
  computes: a VC that is linear is decided by `omega`; one that is not
  (a product of two variables) can be moved to `BitVec n` and decided by
  `bv_decide`, as `oddMul_vc` does. Values as `BitVec` would make every
  VC a bit-vector one, signed ones included, which option (a) avoids.
- **Two builds, two evaluators.** The checked semantics traps on signed
  overflow (the debug build); the erased one wraps (the release build).
  Erasure already relates the two, so the theorem that they never differ
  in a well-typed program is `erasure` itself (`release_eq_debug`).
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
  become worth having once loops or recursion arrive, and they did: λG
  with a store (item 7) has both, and its soundness is progress and
  preservation over a small-step semantics, with λG's evaluator for the
  pure expressions inside it.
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
  a refinement. Slices of other element types and slice construction wait
  for later items. Update came with item 7: in λG with a store, a
  grow-only array is a store object, written in place, and λG's slices are
  the views of whole arrays.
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
  signed operation overflows, no index is out of bounds, and no check
  fails.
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
- `release_eq_debug`: `erasure`, read for overflow. The erased program is
  the release build, in which signed arithmetic wraps; the checked one
  traps on signed overflow, as the debug build aborts. In a well-typed
  program they agree, so no signed operation overflows and the two builds
  never differ. It rests on `IntTy.evalOp_unchecked`: a fixed-width
  primitive that does not go wrong in the checked semantics gives the same
  result unchecked. `wbinop_sound` is the soundness case, with
  `tdiv_range` (signed division stays in range except at `MIN / -1`).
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

Fixed-width integers (`FixedWidth.lean`):

- `sum_typed`: `a + b` on `i32` type-checks with
  `a, b : {ν:i32 | 0 ≤ ν < 2^30}`. `sum_rejected`: with `a, b : i32`, it
  has no type at all, by soundness at `a = b = MAX`, where the checked
  semantics goes wrong. Two `example`s show the builds differ there: the
  checked (debug) semantics goes wrong, the erased (release) program
  returns `-2`. `sum_release`: for the typed sum they agree
  (`release_eq_debug`).
- `incSat_typed`: `guard x < MAX else { x }; x + 1` is well typed with
  `x : i32` unrefined: the guard proves the obligation.
- `isMax_typed`: with `x : {ν:u32 | ν = 2^32 - 1}`,
  `let y = x + 1; y == 0` has type `{ν:bool | ν}`: the refinement is about
  the wrapped value. An `example` runs it.
- `mix_typed`: a hash step, `h * 16777619` on `u32`, keeps `h` odd. Its VC
  is linear with `mod`, and `omega` decides it.
- `oddMul_typed`: the product of two odd `u32` variables is odd. The VC is
  nonlinear; `bvOddMul` decides it over `BitVec 32` with `bv_decide`, and
  `oddMul_vc` carries it back to `Int`. These three are the only uses of
  `bv_decide`.
- `idx_lt_pow32`: a value of `u32 in a` is below `2^32`, whatever `len a`.
  `cast_pow32_aborts`: `2^32 as u32 in a` aborts in every environment, in
  the checked and the erased program.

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
- `u8Index_typed`, `huffman_obl`: the compiler's `ax:intrange` edges are
  discharged from a binding at a fixed-width type. The certificate the
  compiler writes for `samples/12_huffman.goose:39` (a `u8` into a
  256-element array) has no premise left given `c : u8`
  (`huffmanCert_premises`).

λG with a store (`Goose/Ref/`, docs/references.md):

- `step_ok`: **progress and preservation** for the small-step semantics
  with a store, loops and recursive calls: a well-typed configuration does
  not go wrong in one checked step and steps to a well-typed one.
  `run_ok`, `soundness_ref`: no run of a well-typed program goes wrong.
- `step_erase`, `erasure_ref`: erasure, one step at a time and for runs;
  `erased_soundness_ref`: the erased program never goes wrong.
- `call_faithful`, `reach_of_run`, `noalias_of_run`, `restrict_of_run`:
  noalias's `Faithful` premise holds at every call the rule types, so the
  disjointness and `restrict` theorems hold of real runs.
- `valid_rename`, `assign_shift`, `assign_step`, `push_bridge`,
  `push_upper`, `pop_upper`, `call_bridge`: the certificates' `shift`,
  `bridge` and `step` premises are valid in the contexts the write rules
  give.
- `pushIndex_typed`, `aliasPush_untypable`, `receiver_untypable`: a length
  bound across a push; goosew's unsound removal and re-pointed receiver
  have no typing.

`noalias` for slices (`Goose/Noalias/`, docs/noalias.md):

- `disjoint_of_root_ne`: views of distinct allocations never overlap.
- `call_inv`, `Reach.inv`: the compiler's rule (`argOK`) keeps the frame
  invariant down every chain of calls from `main`, given that its placement
  of each argument is faithful (`Faithful`, trusted).
- `disjoint_of_reach`: a parameter the rule accepts views storage no other
  parameter of the frame views.
- `exclusive`, `restrict_contract`: a body that reaches memory only through
  its parameters, its own arrays and globals accesses such a parameter's
  storage only through it, so C11's `restrict` contract (6.7.3.1 ¶4) holds.
- `addto_seq_ne_vec`, `overlap_breaks_contract`: on `addto(a[1..], a[..7])`,
  which the rule refuses (`addto_overlap`), the vectorizer's order computes
  something else and the contract fails.

## Phase 2

In the suggested order:

1. **Slices with `len`, and in-bounds indexing as a refinement.** Done.
   `len` is an uninterpreted measure in the logic, indexing carries
   `0 ≤ i ∧ i < len a`, and the page-7 example is a real one. Slices are
   `[]int` and read-only for now.
2. **Goose index types `u32 in a`.** Done. They became the refinement
   `{x | 0 ≤ x ∧ x < a.len}`, with the implicit conversion to the base
   type, and the checked cast `x as T` arrived with them, its run-time
   check kept by erasure. Soundness then allowed "aborts at a cast" as an
   outcome, and erasure removed only proved checks. The cast took an atom
   and cast only the refinement, and `u32 in a` had no upper bound of its
   own; item 5 gave it one, `< 2^32`, from its base type `u32`, and the
   cast now tests it.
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
   is. λG discharges `0 ≤ len a`, and, given the variable's type, an
   index type's bounds and an integer type's range (`ax:intrange`, since
   item 5); `bcecheck` has no types, so it discharges only the first. The
   rest is the compiler's premise extraction, trusted today. Relating it
   to λG's typing needs loops and mutation (item 7).
   docs/bce-certificates.md has the details. A second compiler with an
   analysis of its own, goosew, writes the same certificates (a patch,
   `--bce-cert`, in `~/Dev/Goose/patches/goosew-bce-cert.patch`), checked
   by the same `Check.ok`: over 2,234 programs, including goosew's own
   source, all 16,258 of its removals are accepted. Its writer names a
   length as it was before a push, and a call's receiver as it was before
   the arguments; with that, the certificates found an unsound removal in
   goosew (a length alias kept across a push), and, with goosew's latest
   soundness fix undone, they reject exactly the two removals that fix was
   for. docs/goosew-certificates.md has the details.
   Since item 7, the `shift`, `bridge` and `step` premises are facts the
   store layer's write rules state (`assign_shift`, `push_bridge`, …), valid
   in the context after the write whenever what they carry was valid
   before; what stays trusted of them is that the compiler's generations
   are the rules' ghosts (docs/references.md, section 4).
4. **Proved optimization hints for the C compiler, starting with `noalias`
   for slices.** Goose's rules on references, slices and resizes imply
   facts C compilers cannot infer (no aliasing; ranges and alignment from
   index types and refinements). Passed to clang as `restrict`/`noalias`,
   `__builtin_assume` or `assume_aligned`, each lets it optimize harder,
   and each is only sound if true: so each gets a Lean theorem (for
   example, "Goose's rules imply these two slices never overlap"). The
   first: `noalias` for slices. **Done for slices; ranges and alignment
   are next.** Goose's *language* gives no noalias: it has no aliasing or
   exclusivity rules (spec §9.1), and `addto(a[1..], a[..7])` passes one
   function a writable and a read-only view of one array that overlap.
   What gives it is the compiler's per-root specialization, with one more
   rule: an argument is noalias when it is a variable of the calling
   activation, or the class of a caller's parameter that is itself
   noalias, and apart from every other argument (`argOK`).
   `disjoint_of_reach` proves that such a parameter's view is disjoint from
   every other parameter's in every frame a run reaches, and
   `restrict_contract` that a body reaching memory only through its
   parameters, its own variables and globals meets C11's contract for
   `restrict` (6.7.3.1) on it; by 6.7.3 ¶8, `restrict` then does not change
   the program's meaning. The compiler's root tracking (`Faithful`) was
   trusted; since item 7 it is a theorem of the store semantics for
   well-typed programs (`call_faithful`, `reach_of_run`), and what stays
   trusted is that the compiler's placement is the one the model's roots
   give (docs/references.md, section 5). A draft compiler patch
   (`goose-noalias.git`, branch `noalias`) emits `restrict` on exactly those
   slice parameters; it passes goose's test suite. On arm64 it pays where
   an output slice holds a value the loop keeps updating (a matrix-vector
   product's `y[i]`, 4-22%), does nothing measurable where clang already
   vectorizes behind a run-time overlap check, and can lose (a 3-tap blur,
   10-18% below 64K elements, where clang builds a slower recurrence); a
   kernel goose itself inlines keeps nothing. docs/noalias.md has the
   details.
5. **Fixed-width integers and overflow obligations.** Signed operations
   gain the VC `MIN ≤ result ≤ MAX` (option (a)). Unsigned ones use
   wrapping semantics, decided by `bv_decide` (option (b)). Done, for
   `i8 … i64` and `u8 … u64` with `+ - * /` and comparisons. Unsigned
   values are `Int`s modulo `2^n`, so their VCs are decided by `omega`
   when linear and by `bv_decide` over `BitVec n` otherwise; the move to
   `BitVec` is done by hand per VC (`oddMul_vc`), not by a general
   translation. `release_eq_debug` shows the release and debug builds
   never differ in a well-typed program. Not modelled: bitwise operations
   (`& | ^ << >>`), `%`, unary negation, conversions other than the
   checked cast (`as!`, truncation), and `len` with a width (slices have
   no maximum length, so `ax:lenmax` stays a premise).
6. **Enums with variant tests** (`s is Rect`) as path conditions, and
   `match` narrowing.
7. **References,** with strong updates or a read-only discipline, the
   largest semantic change. This is where progress and preservation over a
   small-step semantics, with a store, pay off. **Done, for cells and
   grow-only arrays.** Goose updates storage in place and has no aliasing
   rules (spec §9.1), so the model has strong updates of locations; what
   lets refinements survive writes is what Goose's types guarantee:
   static roots, types, and the monotonicity of grow-only arrays. λG is
   unchanged and is the pure sublanguage, evaluated against the view of a
   state (references are transparent, §3.8). A write renames what it may
   change to ghosts (the bounds-check analysis's generations, as a typing
   rule) and states what it knows of the new values; which variables it
   may change follows from roots and kinds. Calls pass references, with
   declared modes; loops carry invariants; functions may recurse.
   `step_ok` is progress and preservation, `soundness_ref` soundness for
   runs, `erasure_ref` erasure. Items 3 and 4 gain: the certificates'
   `shift`, `bridge` and `step` premises are rule facts, and noalias's
   `Faithful` is a theorem. Not modelled: slices as views into store arrays
   (offsets), references stored in memory, shrinks other than `pop`,
   inferred effects, captures, threads. docs/references.md has Goose's rules
   (with evidence), the calculus, the theorems and the limits.
8. **The algorithmic checker.** Bidirectional typing that emits VCs as
   syntax, with well-formedness (sorted, well-scoped predicates), a proof
   that it is sound against `HasType`, and VCs discharged by `omega` or
   `decide`.
9. **Goose-Spring's wiring checker (the spec's §5):** single providers, no
   cycles, lifetimes nested, routes covered, auth before handlers. These are
   decided on finite graphs with `decide` and `omega`, which is level 3 for
   the part of Goose-Spring where it pays off; it may live in goose-spring
   and build on this repository.
