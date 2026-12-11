# Bounds-check certificates from goosew

Phase 2, item 3, for a second compiler. goosew (goose-to-wasm's
self-hosted Goose compiler, `third_party/goosew`) removes bounds checks with
an analysis of its own, unrelated to upstream goose's. A patch to it,
`--bce-cert FILE`, writes a certificate for every removal in the format of
docs/bce-certificates.md, and `bcecheck` judges it with the same checker,
`Check.ok`, whose soundness is `Check.sound`. Nothing in the Lean checker
changed for it.

Over 2,234 programs (goosew's tests, upstream goose's samples and tests, and
goosew's own 76,000-line source) all 16,258 removals have a certificate and
`bcecheck` accepts every one. The certificates found one unsound removal in
goosew, and, on a build with goosew's latest soundness fix taken out, they
reject exactly the two removals that fix was for.

The patch: `~/Dev/Goose/patches/goosew-bce-cert.patch` (one commit on
goose-to-wasm 63e69002, the commit vendored when it was made (the copy has
since moved to dcabf25, onto which the patch is not yet rebased); developed in
`~/Dev/Goose/goosew-bce.git`, branch `bce-cert`), with
`goosew-bce-cert.md` beside it for goosew's author.

## goosew's bounds proof, and the certificate vocabulary

goosew marks a removed check with `F_BOUNDS_PROVEN` (`model.goose`). The
marks that remove a check:

| Where | What | Certificate |
|---|---|---|
| `checker.goose` (index of an index type), `checker.goose` and `optimizer.goose` (constant index into a fixed array; also in `check_body_expr`) | type-level | written after optimization: `ax:idx0`/`ax:idxb`, or `ax:fixed` |
| `opt_check_index` | `a[i]` | `index` |
| `opt_check_slice` | `a[lo..hi]` | `slice` |
| `opt_check_index_cast` (in `checkfree` functions only) | `x as (u32 in a)`, a bound type | `cast`, `bound` |
| `opt_prove_bounds`, signed `/` and `%` by a positive constant | the dividend is non-negative, so the C backend divides unsigned | not a bounds check; counted, not certified |

`opt_prove_bounds` is a forward walk that keeps facts about current values
(`OptBoundState`) and forgets them when a value may change. Every kind of
fact is one or two difference edges:

| Fact (`optimizer.goose`) | Edges | Stated by (`why`) |
|---|---|---|
| guard `(k, a)`: `0 <= k < a.len` | `0 ≤ k`; `k ≤ len a − 1`; with `pos`, `0 ≤ k − 1` | `cond`, `check` (after `a[k]`), `for`, `assign` (`let j = i`, `x & (len−1)`), `inv` (descending `while`), `len` (`resize(n, i+1)`) |
| guard `(k, −2, c)`: `0 <= k < c` | `0 ≤ k`; `k ≤ 0 + (c − 1)` | `cond`, `check` (fixed array), `for` (constant range), `assign`, `inv` |
| nonneg `k` | `0 ≤ k` | `cond`, `check`, `for`, `assign`, `inv`, `step` (`i++` on a guarded `i`) |
| alias `n == a.len + d` | `n ≤ len a + d`; unless `le_only`, `len a ≤ n − d` | `assign` (`let n = a.len − c`, `a.len / k`), `cond` (`i <= n`) |
| minimum length `a.len >= m` | `0 ≤ len a − m` | `cond`, `len` (literal, string, `push`, `resize`, a `for` loop that pushes every round) |
| length order `a.len <= b.len` (both ways if equal) | `len a ≤ len b` | `cond`, `assign` (slice binding) |

Axioms the writer adds for the bases involved: `ax:len0` (`0 ≤ len a`,
discharged by λG), `ax:fixed` (a `T[n]` has length `n`), `ax:intrange` (an
integer type's range), `ax:idx0`/`ax:idxb` (an index type's bounds) and
`ax:boundb` (a bound type's, `x ≤ len a`). A term that is no variable,
constant or length is a one-shot base `t:<node>` bounded by `term` edges
from what the analysis knows of the operation (`opt_upper_bound_const_bs`,
`opt_is_nonneg`, `opt_match_inbounds_into`).

So every fact maps to the existing vocabulary, option (a): new names are
only new premise classes (`ax:fixed`, `ax:boundb`, `bridge`), which
`bcecheck` counts as premises like any `src`, and the base suffixes below,
which its parser reads as part of an opaque name.

The writer does not mirror goosew's rules. At each removal it turns every
fact alive there into edges and searches, for each query the kind asks, a
shortest path (Bellman-Ford), or a negative cycle if the facts contradict.
A rule that combines facts wrongly therefore finds no path within the bound
and the record is rejected.

### Names, and the two writer rules

goosew forgets rather than versions, so a base names its value at the check:
`v:<name>.<symbol>`, `l:<name>.<symbol>`, `l:<name>.<symbol>.<field>.<id>`.
Two things goosew keeps across a change need a name for the old value:

- **A push or append** grows a length and the analysis keeps what it knew of
  it (only length orders are forgotten). Each fact records the number of
  pushes seen when it was stated; if its array was pushed to since, the
  writer names the old length `l:a.1#t<n>` and adds `l:a#t<n> ≤ l:a`
  (`bridge`, a push only grows). The fact still bounds the length from
  above, no longer from below. A push through a reference ages every array
  a reference may name (global, captured, address-taken, reference) with its
  element type.
- **A call's postcondition about its receiver** (`r.push(x)`: `r.len ≥ 1`)
  is about the array the receiver named before the arguments ran. If the
  receiver goes through a reference and an argument may write, the writer
  names it `l:r.4#pre<call>`, which no term names.

A derivation that needs either fact the other way does not link, and the
record is rejected.

## Running it

```sh
goosew prog.goose --target c -O2 -o prog.c --bce-cert prog.cert
goosew prog.goose --check --target c -O2 --bce-cert prog.cert   # the same file
.lake/build/bin/bcecheck prog.cert
```

`--check` alone checks for goosew's default target, direct Wasm, where it
removes a few more checks; a certificate describes the compile that wrote
it. With the flag the bounds proof runs serially and the build cache is off.

## Results

Each program at `-O2`. Records are removals (one per removed check, in the
program and the library code it uses). Programs that did not compile fail
without the patch too.

C target:

| Programs | Count | Compiled | Records | Index | Slice | Accepted | Rejected | Unexplained |
|---|---|---|---|---|---|---|---|---|
| upstream goose: samples, test/stdlib, test/codegen, test/optimizer (the 399 of docs/bce-certificates.md) | 399 | 392 | 6,596 | 6,065 | 531 | 6,596 | 0 | 0 |
| goose-to-wasm `tests/**/*.goose` | 1,937 | 1,414 | 1,623 | 1,128 | 495 | 1,623 | 0 | 0 |
| upstream goose: test/runtime, storage, lifetimes, typing, threads, goose_in_goose | 443 | 427 | 1,930 | 1,382 | 548 | 1,930 | 0 | 0 |
| goosew's source, `third_party/goosew/selfhost/main.goose` | 1 | 1 | 6,109 | 5,646 | 463 | 6,109 | 0 | 0 |
| total | 2,780 | 2,234 | 16,258 | 14,221 | 2,037 | 16,258 | 0 | 0 |

Direct Wasm (`--check -O2`): 2,274 compiled, 17,562 records, all accepted.

- No contradictions, no unexplained records. No `cast` or `bound` records:
  goosew judges those conversions only in `checkfree` functions, and none
  here proves one.
- Premises of the accepted records (C, the three test corpora): `for`
  3,836, `ax:fixed` 2,821, `check` 2,414, `cond` 2,293, `len` 1,441, `inv`
  1,343, `assign` 864, `term` 296, `bridge` 200, `ax:idxb` 192, `ax:idx0`
  189, `ax:intrange` 88; and 594 `ax:len0` edges λG discharges. goosew's
  source: `cond` 4,668, `check` 4,506, `for` 1,768, `assign` 542, `ax:fixed`
  202, `inv` 68, `len` 35, `term` 14, `bridge` 10, others 3; 389 `ax:len0`.
- The generated C is byte-identical with and without the flag, and to
  unpatched 63e69002's, for every compiled program including goosew itself.
- Not covered: 613 signed divisions and remainders compiled as unsigned on
  the strength of the same facts.

For comparison, upstream goose removes 10,424 checks in the same 399
programs (docs/bce-certificates.md), goosew 6,596.

## Validation: goosew's receiver fix, taken out

goosew's commit 63e69002 fixed two unsound removals
(`test/optimizer/bce_receiver_push.goose` and `bce_receiver_limited.goose`
in upstream goose): `r.push(change())`, where `change` re-points the
reference `r` at an empty array, then `r[r.len - 1]`. A scratch build of the
patch with the fix's guards undone (`opt_receiver_stable` returning true,
`r_min_imm` back to `r_imm`):

| Build | `bce_receiver_push` | `bce_receiver_limited` | the 399 programs |
|---|---|---|---|
| 63e69002 + patch | check kept, no record | check kept, no record | 6,596 records, all accepted |
| fix undone + patch | removed, **rejected** | removed, **rejected** | 6,612 records: 6,610 accepted, those 2 rejected |
| fix undone + patch without the `#pre` rule (control) | removed, accepted | removed, accepted | |

```
C 1 index bce_receiver_push.goose:9 main
T l:r.4 -1
T l:r.4 0
P
E 0 l:r.4#pre36 -1 len@7
P
```

The 14 other removals the fix costs are accepted, and those programs print
the same at `-O2` as at `-O0`. So the certificates separate the two unsound
removals from the sound ones. What rejects them is a writer rule, not the
checker's arithmetic: the checker validates derivations and takes premises
on trust, and with the rule off the same derivation is accepted. That the
rule is right is the writer's claim, an aliasing model of its own, small
and independent of goosew's kill logic, but trusted. `Goose/BCE/Examples.lean`
section 5 has both records as `Check` values: `receiverCert_rejected`
(`ok = false`) and `receiverFlat_ok` (`ok = true`), by `decide`.

## An unsound removal in goosew

An exact length alias (`OptLenAlias` with `le_only` false) survives a push
to its array: on growth `opt_prove_call_post` (builtin 24), and
`opt_invalidate_call` (24 and 25, also the loop pre-scan) and
`opt_replay_mutations` after a join, forget only length orders. Rule 3 of
`opt_check_index` then reads `n - 1` as `a.len - 1`:

```goose
fn main() {
    var a: i64[>..] = [];
    let n = a.len;
    a.push(5);
    print(a[n - 1]);
}
```

At `-O0`: `goose runtime error: index -1 out of bounds (length 1)`, exit 1.
At `-O2` the check is gone and the program reads `a[-1]` (exit 138, SIGBUS,
macOS arm64). The same happens with the push in a branch, through a
reference `r .= a`, and in a loop body. The certificate:

```
C 1 index alias_push.goose:7 main
T v:n.3 -1
T l:a.1 0
P
E 0 l:a.1 -1 len@6
E l:a.1#t0 v:n.3 0 assign@5
P
E v:n.3 l:a.1#t0 0 assign@5
E l:a.1#t0 l:a.1 0 bridge@6
```

is rejected: the alias bounds `n` by the length before the push, from above
only (`aliasPushCert_rejected`; written with one name for both lengths it
would be accepted, `aliasPushFlat_ok`, and its premise `len a ≤ n` is
false). Before the push versions, goosew's own source showed it too:
`life_cell` (`checker_lifetimes.goose:2765`) keeps `index == l.cells.len`
across `l.cells.push(…)`, and with the check of `l.cells[index]` that made
six certificates in it contradictions, accepted as unreachable code. Those
removals rest on the completed check of `l.cells[index]` at :2767, and with
the push versions that is the derivation the certificates give. A fix for goosew: on a push or append, make the
receiver's exact aliases (and, through a reference, those of arrays it may
name with its element type) `le_only`. The reproducers are in the patch's
notes.

## What is validated, and what is trusted

As for upstream (docs/bce-certificates.md): the checker validates the
arithmetic of each removal, which here means that goosew's rules combine its
facts correctly; the premises, that each fact holds at the check, are
trusted. Specific to goosew:

- **Kills** are goosew's: a fact is taken to be about the current value
  because goosew has not forgotten it (its aliasing and call effects). The
  two writer rules check two kinds of kill independently (growth, and a
  receiver re-pointed by its arguments); the rest is trusted. Both rules
  are rules of λG with a store (item 7, docs/references.md section 4): a
  push-versioned length is the push rule's ghost with its bridge
  (`push_bridge`, `push_upper`), a `#pre` receiver is a reference bound
  before the arguments; the two unsound programs go wrong and have no
  typing (`aliasPush_untypable`, `receiver_untypable`).
- The rules ride on goosew's walk: its loop pre-scan ages the lengths a
  loop body pushes to (past the scan's budget goosew forgets every fact on a
  mutable array, `opt_kill_mutable_all`, so nothing stale survives unaged).
  A push in a branch that returns also ages the length after the join, so a
  lower-bound fact goosew rightly keeps there would be rejected. None was,
  over the programs above.
- **Terms**: `x - c` as the value of `x` minus `c` (no wrap), and the `term`
  edges of one-shot bases, as upstream's `TermOf`.
- `bcecheck` has no types, so `ax:intrange`, `ax:idx0` and `ax:idxb` stay
  premises (λG discharges them given the bindings); `ax:fixed` and
  `ax:boundb` have no λG counterpart yet.

## Next steps

- The patch to goosew's author, with the bug report; the fix above, after
  which the four reproducers keep their checks.
- A `nonneg` kind (obligation `0 ≤ x`) in `Kind`, for the 613 divisions,
  with `Kind.obl_of_goals` extended; small.
- Variable types in the certificate (as for upstream), so `bcecheck`
  discharges the type axioms, and `ax:fixed` once λG has fixed arrays.
- A premise checker for the easy classes (`cond`, `for`, `check`) against
  the source at the line named, as for upstream.
