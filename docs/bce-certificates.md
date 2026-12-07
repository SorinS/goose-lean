# Bounds-check certificates

Phase 2, item 3: a per-build checker for the goose compiler's bounds-check
elimination (BCE). The compiler removes the array and slice bounds checks it
can prove unnecessary. With `--bce-cert FILE` it also writes *why* each one
was removed, and `bcecheck` (this repository, `lake build`) validates every
removal against a checker whose soundness is proved in Lean.

This note says what a certificate contains, what the checker validates and
proves, and what it takes on trust today.

## What BCE does

`src/bce.h` (about 4,800 lines) is a flow-sensitive analysis over difference
constraints. Its *bases* are the constant zero, integer variables, array and
slice lengths (`len(place)`) and one-shot bases for values an operation
bounds (`h % n`). A *fact* is `l ≤ r + c` for two bases and a constant. A
base carries a *generation*: a write to a variable or a length opens a new
generation, and facts about the old one stay true of the old value. So `i#3`
and `i#4` are two different values, and the certificate names them so.

Facts come from `for` headers, `if`/`while`/`assert` conditions, completed
checks (past `a[i]`, `0 ≤ i < len a`), assignments, `+=`/`-=` shifts,
generation bridges of monotone variables and lengths, exact lengths
(literals, `resize`, `push`, slice bindings), integer `match` arms, facts
every call site proves about a function's parameters, joins of branches,
the ranges of `%`, `&`, `/`, `>>`, `*` and casts, and inferred loop
invariants.

To remove a check, the analysis asks *queries* `l ≤ r + c`. It answers one by
a shortest path from `l` to `r` over the facts and a few axioms (Bellman-Ford,
`DistsFrom`): a path `l ≤ b₁ + c₁, b₁ ≤ b₂ + c₂, …, bₖ ≤ r + cₖ` whose
constants sum to at most `c` proves the query. The path is the derivation.

| Removed check | Terms | Queries (`l ≤ r + c`) |
|---|---|---|
| `a[i]` (`index`) | `i = bᵢ + oᵢ`, `len a = bₙ + oₙ` | `0 ≤ bᵢ + oᵢ`; `bᵢ ≤ bₙ + (oₙ − oᵢ − 1)` |
| `x as u32 in a` (`cast`) | as for `index` | as for `index` |
| a bound type, `0 ≤ x ≤ len a` (`bound`) | `x`, `len a` | `0 ≤ bₓ + oₓ`; `bₓ ≤ bₙ + (oₙ − oₓ)` |
| `a[lo..hi]` (`slice`) | `lo`, `hi`, `len a` | `0 ≤ lo`; `lo ≤ hi`; `hi ≤ len a` |
| `a.pop()` on a non-empty array (`pop`) | `len a` | `0 ≤ bₙ + (oₙ − 1)` |

These are exactly the queries of `JudgeIndex`, `JudgeIndexCast`,
`JudgeSlice` and the `pop` case of `Call::BceWalk`.

## The certificate

`goose --bce-cert FILE prog.goose` writes one record per removed check, in
the order the analysis judged them:

```
bce-cert 1
C <n> <kind> <file>:<line> <fn>    a removed check; kind: index cast bound slice pop
T <base> <off>                     the terms, in the kind's order (table above)
P                                  a chain: one path per query, in the kind's order
Q                                  or a contradiction (below)
E <l> <r> <w> <why>                an edge l ≤ r + w of the current path
U <reason>                         no derivation could be recorded
W mixed <file>:<line> …            a check judged both removed and kept
# …                                a comment; the last one gives the totals
```

A base is `0`, `v:<name>.<id>#<gen>` (a variable at a generation),
`l:<root>.<place>#<gen>` (a length) or `t:<id>` (a one-shot base). `why` is
either an axiom, `ax:<name>`, or the fact's source, `<kind>@<line>`, with
`<what it was derived from` for a shifted or joined fact (`shift@19<cond@12`,
`join@30<(assign@29|cond@27)`), to a bounded depth. A line in another file
than the check's is `kind@file:line`.

An example, `s[i]` inside `while i < s.len { … i += 1; }` after
`if s.len > 0 && s[0] == '-' { i = 1; }` (from the compiler's
`test/optimizer/bce_digit_loops.goose`):

```
C 2 index bce_digit_loops.goose:13 scan
T v:i.0#80 0
T l:s.0#0 0
P
E 0 v:i.0#77 0 join@9
E v:i.0#77 v:i.0#80 0 bridge@16
P
E v:i.0#80 l:s.0#0 -1 cond@12
```

`0 ≤ i#77` holds after the `if` (both branches), `i` only grows
(`i#77 ≤ i#80`), and the loop condition gives `i#80 ≤ len s − 1`.

**Contradictions.** Where the facts contradict each other, the code is
unreachable: an inlined copy of a function under a condition its arguments
rule out (`if n > 20` in a `sort` inlined for a five-element array, with
`n == xs.len`). The shortest-path search then finds a cycle of negative
weight, and every query "holds". The certificate says so honestly: a `Q`
path is a cycle `b ≤ … ≤ b + s` with `s < 0` whose edges are the
contradicting facts. The checker accepts it as a derivation of any goal.

**Unexplained.** If the compiler cannot read a derivation back (`U
no-path`), the record says so and the check is counted, not hidden. Over the
programs below there are none.

## The checker, and what is proved

`Goose/BCE/Cert.lean` states the certificate in λG's refinement logic. A
base is one λG term (`0`, `x`, or `len a`), an edge `l ≤ r + w` is the
predicate `l ≤ r + w` (`Edge.pred`), and each kind's obligation is a λG
predicate (`Kind.obl`): for `index`, `0 ≤ i ∧ i < len a`, which is λG's
`inBounds a i`.

`Check.ok : Check → Bool` is the checker. It computes the queries from the
kind and the terms itself (`Kind.goals`; a certificate cannot choose its own
goals), then checks that each path is a chain from the query's left base to
its right one whose constants sum to at most the query's constant
(`chain`, `Goal.check`), or a cycle summing below zero.

Theorems, all with `#print axioms` = `[propext, Quot.sound]`:

- `chain_sound`: if edges link `l` to `r` with sum `s` and each edge holds,
  then `l ≤ r + s`.
- `Goal.check_sound`: a checked path proves its goal wherever its edges
  hold (a contradiction because no environment satisfies all its edges).
- `Kind.obl_of_goals`: each kind's queries imply its obligation.
- `Edge.selfOK_sound`: the edges λG proves itself hold under the context:
  `0 ≤ len a`, an index type's upper bound, and (since phase 2 item 5) a
  fixed-width integer type's range, `ax:intrange` and `ax:idx0`, for a
  variable the context binds at that type.
- **`Check.sound`**: if `c.ok = true` and each premise of `c` is valid
  under `Γ` (`Valid Γ e.pred`), then `Valid Γ (c.kind.obl c.terms)`.
- **`index_typed_of_cert`**: for `a[i]`, with `i` of any integer type, an
  accepted certificate whose premises are valid under `Γ` gives
  `Δ; Γ ⊢ a[i] : int` (`HasType.index`).
  The typing derivation the erasure theorems (`erasure`,
  `erased_soundness`) take is then there: the removed check could not
  have failed.
- **`cast_sub_of_cert`** and `cast_as_ann_of_cert`: for `x as u32 in a`
  with `x : u32`, an accepted certificate gives
  `Γ ⊢ {ν:u32 | ν = x} <: u32 in a`, so the checked cast can be the
  ascription `x : u32 in a`, which erasure removes. Since item 5,
  `u32 in a` has the base type `u32`, so the upper bound `x < 2^32` is part
  of the subtyping; for `x : u32` it is `x`'s own type's. For a wider `x`
  (`u64`, `i64`) neither the certificate nor the compiler's run-time test
  covers it: the reference has `x as (uN in a)` abort unless
  `0 <= x < a.len`, which implies `x < 2^32` only when `a.len ≤ 2^32`.
  That is a question for the compiler (does it rule out longer arrays, or
  truncate?), and the theorem is stated for `x : u32`.

`Goose/BCE/Examples.lean` runs these by `decide`: a `for` header's
certificate, from which `a[i]` type-checks under the header's conditions; an
index type `u32 in a`, whose two edges λG discharges from the binding, so
the certificate has no premises left; a contradiction; a `u8` index whose
`ax:intrange` edges λG discharges from the binding; and the record the
compiler writes for `samples/12_huffman.goose:39`, which given `c : u8` has
no premise left.

`bcecheck` (`BceCheck.lean`, `Goose/BCE/Parse.lean`) reads a certificate
file and runs `Check.ok` on every record, with `Γ = []`. It reports accepted,
rejected and unexplained records per kind, the contradictions, and the
premises the accepted ones rest on, by class. It exits 1 if any record is
rejected or unreadable.

## What is validated, and what is trusted

**Validated, per build:** that every removed check has a derivation, and
that the derivation is valid: the paths link the right bases, their sums
meet the bounds the checker computed for the check's kind, and so the
obligation follows from the premises. That is the arithmetic of the
analysis, which is where a bug in a shortest-path search, a saturating sum,
an offset or a slack would show: this part of the compiler is no longer
trusted.

**Discharged in λG:** `0 ≤ len a` (`ax:len0`), true of every value
(`Val.len_nonneg`). An index type's upper bound (`ax:idxb`) when the
context binds the variable as `u32 in a`. And, since phase 2 item 5, a
fixed-width integer type's range (`ax:intrange`, and the lower bound
`ax:idx0`) when the context binds the variable at that type: the range is
part of the type's meaning. `bcecheck` runs with an empty context, since a
certificate names variables but not their types, so on real certificates
only `ax:len0` is discharged and the typed axioms are counted as premises.
They are rare: over 167 programs (`samples`, `test/stdlib`,
`test/optimizer/bce_*`) there are 69 `ax:intrange` edges and 8 `ax:idxb`
edges, against 355 `ax:len0`; the two programs in the results below have
none. If the compiler wrote each variable's declared type into the
certificate, `bcecheck` could build the context from it and discharge
them; it does not today. `ax:lenmax` (`len ≤ 2^48`) is not dischargeable:
λG's slices have no maximum length.

**Trusted today: the premises.** That each fact holds at the program point
where the check is. This is premise extraction, and it is the compiler's:

| Class | Where it comes from | Relation to λG |
|---|---|---|
| `cond` | `if`/`while`/`assert` conditions, `&&`/`||` operands | a path condition, as `if` and `guard` add `.cond` to Γ; the gap is the compiler's reading of a machine comparison as a difference fact (no wrap, signedness) |
| `for` | a `for` header: `lo ≤ i ≤ hi − 1` | λG has no loops yet; in a model with them, the loop variable's type |
| `check` | a completed check | sound because the program stops otherwise; a λG rule would add `inBounds` to Γ after `a[i]` |
| `assign` | `let x = e`, `x = e` | λG's exact result types: `ν = x + y` on a signed type, with the obligation that it is in range, and `ν = (x + y) mod 2^n` on an unsigned one (item 5) |
| `shift`, `bridge`, `step` | `x += c` moving facts, monotone variables across generations | since item 7, facts the store layer's write rules state, valid after the write whenever what they carry was valid before (`assign_shift`, `assign_step`, `push_bridge`, `push_upper`, `pop_upper`, `call_bridge`; docs/references.md section 4) |
| `len` | exact lengths: literal, `resize`, `push`, a slice's bounds | slices are read-only in λG |
| `join` | both branches of a join imply it | a flow-sensitive model |
| `entry` | what every call site proves about the parameters | the analogue of a parameter refinement, inferred rather than declared |
| `term`, `ax:tmp` | the ranges of `%`, `&`, `/`, `>>`, `*`, casts | λG has fixed-width `+ - * /` (item 5), but not `%`, `&`, `>>` or truncating casts |
| `inv`, `ax:ge0`, `ax:lelen` | loop invariants the compiler inferred and checked | trusted: the recording pass's induction |
| `ax:intrange` | a sub-64-bit integer's storage range | discharged by λG given the binding at its type (item 5); `bcecheck` has no types |
| `ax:lenmax` | `len ≤ 2^48` (the address space) | a runtime guarantee; λG's slices have no maximum length |
| `ax:idx0`, `ax:idxb` | an index or bound type | discharged by λG given the binding (`ax:idx0` from any unsigned type) |
| `match` | an integer `match` arm's range | variant tests are item 6 |

Two more things are trusted with the premises:

- **The terms.** `T` says that the index expression's value is `base + off`
  (`i + 1` is `i#3 + 1`). That is `TermOf`, including its no-wrap side
  conditions.
- **Generations, and so aliasing.** Each `(variable, generation)` is a
  distinct λG variable, so a fact about `len(a)#0` is only as good as the
  analysis's kills: every write or resize that may reach `a`'s storage must
  have opened a new generation. That is the aliasing analysis (reference
  provenance, effect summaries of calls), the largest trusted part. Item 7
  models it: in λG with a store a generation is a ghost the write rules
  introduce, a write renames exactly what its roots and kinds say it may
  reach, and the facts carried across (`shift`, `bridge`, `step`) are
  theorems (`valid_rename` and the rest). What stays trusted is that the
  compiler's generations are those ghosts: that its kill set covers what
  the rule renames, and that the write between two generations is the one
  the premise's kind says.

Closing the gap means relating each premise to λG's typing of the
function. Two routes: translate each function into λG (loops and mutation
first, item 7; fixed-width integers are item 5, done) and show each premise is a
consequence of the typing context at the check; or a premise checker that
re-derives the easy classes (`cond`, `for`, `check`, `assign`) from the
source at the line the certificate names, leaving the analysis-specific
ones (`join`, `bridge`, invariants, aliasing) trusted. Neither is done for
whole functions; item 7 gives the first route its mutation rules, and
proves the mutation classes sound against them.

Not covered by certificates: codegen omits the check of a constant index
into a fixed-size array (`IndexLoc`) without the pass, which is a type-level
fact. Speculation probes (`ProbeRight`) and `IndexInRangeByType` decide
whether an operand may be evaluated early, not whether its check is
removed. A hoisted check (`EmitHoistedCheck`) is moved, not removed.

## Behaviour

`--bce-cert` changes no generated code. With it, the pass records each
fact's source and, for each removal, reruns the query once to record the
path; without it, neither happens and no decision reads either. Checked:
the generated C and the `--bce-lines` output are identical with and without
the flag, and against the unmodified compiler, for 399 programs (the
samples, `test/stdlib`, `test/codegen` and `test/optimizer`), and the
compiler's test suite passes. The patch adds `test/bce_cert.py` to that
suite: the format, a record per elided check, each path's arithmetic
(an independent Python re-check, without the proof), and the same C with
the flag, over `test/optimizer/bce_*.goose`.

## Results

Each program compiled at the default `-O2` with `--check --bce-cert`; the
counts cover the whole compile (the program and the standard library code it
instantiates). Every removed check has a record.

| Program | Index removed | Slice removed | Records | Accepted | Rejected | Unexplained | Of them contradictions |
|---|---|---|---|---|---|---|---|
| `stdlib/hex.goose` via `test/stdlib/stdlib_hex.goose` (PR #445) | 41/74 | 28/49 | 69 | 69 | 0 | 0 | 6 |
| `test/stdlib/stdlib_base64.goose` | 82/100 | 22/36 | 104 | 104 | 0 | 0 | 0 |
| `samples/09_sorting.goose` | 237/310 | 16/30 | 257 (4 pops) | 257 | 0 | 0 | 66 |
| `samples/22_image_filters.goose` | 60/63 | 14/16 | 74 | 74 | 0 | 0 | 0 |
| `samples/07_sieve.goose` | 29/33 | 0/3 | 29 | 29 | 0 | 0 | 0 |
| all 399 programs above | 9178 | 1046 | 10424 (200 pops) | 10424 | 0 | 0 | 159 |

Before contradictions were certified as such, the checker rejected 10
records and 149 had no path: the compiler's path read-back met the negative
cycle. They were all unreachable code, which is what made the checker's
rejection worth having: a removal whose derivation is not what the compiler
says it is shows up.

## goosew

goosew, the second compiler in `third_party/goosew`, writes the same format
with a patch (docs/goosew-certificates.md), and `bcecheck` judges it
unchanged. Its records add premise classes, which the checker counts like
any other: `ax:fixed` (a fixed array `T[n]` has length `n`), `ax:boundb` (a
bound type's `x ≤ len a`) and `bridge` (a length before a push is at most
the length after). Its bases name a value at the check (`v:i.42`,
`l:a.7`, `t:<node>` for an operation, `l:_<node>` for the length of an
expression that is no variable), with two suffixes for a length as it was
earlier, `#t<n>` (before a push) and `#pre<call>` (a call's receiver before
its arguments); to the parser they are part of an opaque name.
