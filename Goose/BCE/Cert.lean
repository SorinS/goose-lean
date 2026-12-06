import Goose.Core.Soundness

/-!
# Bounds-check certificates: the checker, and why it is sound

The goose compiler removes the array and slice bounds checks it can prove
unnecessary (`src/bce.h`). With `--bce-cert FILE` it also writes why: for
each removed check, the obligation over the analysis's terms and, for each
query the removal rests on, a chain of difference constraints

  `l ≤ b₁ + c₁`, `b₁ ≤ b₂ + c₂`, …, `bₖ ≤ r + cₖ`

whose constants sum to at most the bound asked for. The analysis is a
shortest-path search over such constraints, so the chain is the path it
found. Each link is a premise: a fact the analysis collected (from a `for`
header, a condition, an earlier check, an assignment, …) or one of its
axioms (`0 ≤ len`, an integer type's range, an index type's bound, …).

This file states the certificate in λG's refinement logic and proves the
checker sound: if `Check.ok` accepts a certificate, then the check's
obligation (`0 ≤ i ∧ i < len a` for an index) is valid under every context
in which the certificate's premises are valid. Some premises the checker
discharges itself, because λG proves them: `0 ≤ len a`; the two bounds of
an index type `u32 in a` that the context binds; and the range of a
fixed-width integer type (`ax:intrange`, and `ax:idx0` for an unsigned
one) that the context binds a variable at. The others it reports as
premises; that the compiler extracted them correctly is not checked here
(docs/bce-certificates.md).

A base of the analysis is the constant zero, an integer variable, or a
slice's length. It is one λG term: `0`, `x` or `len a`. The compiler names
each version of a variable separately (`i#3`, `i#4`: the analysis pins
values by generation), and so does the certificate: to λG they are distinct
variables.
-/

namespace Goose.BCE

open Goose.Core

/-! ## Certificates -/

/-- A base of the difference-constraint domain. -/
inductive Base where
  | zero
  | var (x : Var)
  | len (a : Var)
  deriving DecidableEq, Repr

/-- The λG term a base stands for. -/
def Base.term : Base → ITerm
  | .zero => .const 0
  | .var x => .var x
  | .len a => .len a

/-- A term of the analysis: a base plus a constant offset. The index `i + 1`
is `⟨i, 1⟩`, the length `a.len` is `⟨len a, 0⟩`. -/
structure Term where
  b : Base
  off : Int
  deriving DecidableEq, Repr

def Term.iterm (t : Term) : ITerm := .add t.b.term (.const t.off)

/-- Why an edge holds, as the certificate says. `len0` is the axiom
`0 ≤ len`; `idx0` and `idxb` are an index type's two bounds; `intrange` is
a fixed-width integer type's range; `src` is any other fact or axiom, named
by the string the compiler gave. -/
inductive Why where
  | len0
  | idx0
  | idxb
  | intrange
  | src (s : String)
  deriving DecidableEq, Repr

/-- An edge `l ≤ r + w` of a derivation. -/
structure Edge where
  l : Base
  r : Base
  w : Int
  why : Why
  deriving DecidableEq, Repr

/-- The premise an edge states, as a λG predicate. -/
def Edge.pred (e : Edge) : Pred := .le e.l.term (.add e.r.term (.const e.w))

/-- What is being removed. `index`: `a[i]`. `cast`: the conversion
`x as u32 in a`, whose test is `a[x]`'s. `bound`: a conversion into a bound
type, `0 ≤ x ≤ len a`. `slice`: `a[lo..hi]`. `pop`: popping a non-empty
array. -/
inductive Kind where
  | index
  | cast
  | bound
  | slice
  | pop
  deriving DecidableEq, Repr

/-- The derivation of one query. `chain es`: the edges link the query's two
ends. `contra es`: the edges form a cycle of negative weight, `b ≤ b + s`
with `s < 0`, so the premises contradict each other: the check sits in
code that cannot run (an inlined copy under a condition its arguments
rule out, say), and every query holds there. -/
inductive Path where
  | chain (es : List Edge)
  | contra (es : List Edge)
  deriving Repr

def Path.edges : Path → List Edge
  | .chain es | .contra es => es

/-- One removed check: its kind, its terms (in the kind's order), and one
path per query (in the same order as `Kind.goals`). -/
structure Check where
  kind : Kind
  terms : List Term
  paths : List Path
  deriving Repr

/-- A goal `l ≤ r + c`, which one path has to prove. -/
structure Goal where
  l : Base
  r : Base
  c : Int
  deriving DecidableEq, Repr

def Goal.pred (g : Goal) : Pred := .le g.l.term (.add g.r.term (.const g.c))

/-! ## The obligations

Each kind's obligation, and the queries the compiler asks for it. The
checker computes the queries from the terms itself: a certificate cannot
choose its own goals. -/

/-- The queries whose paths a certificate of this kind supplies. These are
the compiler's own (`JudgeIndex`, `JudgeIndexCast`, `JudgeSlice`, pop). -/
def Kind.goals : Kind → List Term → Option (List Goal)
  | .index, [i, n] | .cast, [i, n] =>
    some [⟨.zero, i.b, i.off⟩, ⟨i.b, n.b, n.off - i.off - 1⟩]
  | .bound, [i, n] => some [⟨.zero, i.b, i.off⟩, ⟨i.b, n.b, n.off - i.off⟩]
  | .slice, [lo, hi, n] =>
    some [⟨.zero, lo.b, lo.off⟩, ⟨lo.b, hi.b, hi.off - lo.off⟩, ⟨hi.b, n.b, n.off - hi.off⟩]
  | .pop, [n] => some [⟨.zero, n.b, n.off - 1⟩]
  | _, _ => none

/-- The obligation, as a λG predicate: what has to hold for the removed check
to be one that could not have failed. -/
def Kind.obl : Kind → List Term → Pred
  | .index, [i, n] | .cast, [i, n] => .and (.le (.const 0) i.iterm) (.lt i.iterm n.iterm)
  | .bound, [i, n] => .and (.le (.const 0) i.iterm) (.le i.iterm n.iterm)
  | .slice, [lo, hi, n] =>
    .and (.le (.const 0) lo.iterm) (.and (.le lo.iterm hi.iterm) (.le hi.iterm n.iterm))
  | .pop, [n] => .lt (.const 0) n.iterm
  | _, _ => .ff

/-! ## The checker -/

/-- The sum of a chain of edges from `l` to `r`, when the edges link up:
each starts where the previous one ends. The empty chain links `l` to
itself, with sum `0`. -/
def chain : Base → Base → List Edge → Option Int
  | l, r, [] => if l = r then some 0 else none
  | l, r, e :: es => if e.l = l then (chain e.r r es).map (e.w + ·) else none

/-- A chain proves a goal when it links the goal's ends with a sum at most
the goal's constant. A contradiction proves any goal when it is a cycle
whose sum is below zero. -/
def Goal.check (g : Goal) : Path → Bool
  | .chain es =>
    match chain g.l g.r es with
    | some s => decide (s ≤ g.c)
    | none => false
  | .contra [] => false
  | .contra (e :: es) =>
    match chain e.l e.l (e :: es) with
    | some s => decide (s < 0)
    | none => false

/-- Every goal has its path, in order. -/
def checkAll : List Goal → List Path → Bool
  | [], [] => true
  | g :: gs, p :: ps => g.check p && checkAll gs ps
  | _, _ => false

/-- **The checker.** The certificate's paths prove the goals the checker
computed from its kind and terms. -/
def Check.ok (c : Check) : Bool :=
  match c.kind.goals c.terms with
  | some gs => checkAll gs c.paths
  | none => false

/-- The fixed-width type `k` when the entry binds `x` at `k`. -/
def wordOf (x : Var) : Entry → Option IntTy
  | .bind y ⟨.word k, _⟩ => if y = x then some k else none
  | _ => none

/-- `Γ` binds `x` at a fixed-width type whose range satisfies `ok`. -/
def boundWord (Γ : Ctx) (x : Var) (ok : IntTy → Bool) : Bool :=
  Γ.any fun en => match wordOf x en with
    | some k => ok k
    | none => false

/-- Whether λG proves an edge outright under `Γ`, so that it is no premise:
`0 ≤ len a + w` for `w ≥ 0`; an index type's upper bound, `x ≤ len a - 1`,
for a variable `Γ` binds as `x : u32 in a`; and a fixed-width type's range,
`0 ≤ x + w` and `x ≤ 0 + w`, for a variable `Γ` binds at a type whose range
is inside them (the lower bound of an index type, `ax:idx0`, is that of
`u32`). -/
def Edge.selfOK (Γ : Ctx) (e : Edge) : Bool :=
  match e.why, e.l, e.r with
  | .len0, .zero, .len _ => decide (0 ≤ e.w)
  | .idx0, .zero, .var x | .intrange, .zero, .var x =>
    boundWord Γ x fun k => decide (0 ≤ k.min + e.w)
  | .intrange, .var x, .zero => boundWord Γ x fun k => decide (k.max ≤ e.w)
  | .idxb, .var x, .len a => decide (-1 ≤ e.w) && Γ.contains (.bind x (RType.idx a))
  | _, _, _ => false

/-- The edges of a certificate the checker does not discharge itself: its
premises. -/
def Check.premises (Γ : Ctx) (c : Check) : List Edge :=
  (c.paths.flatMap Path.edges).filter fun e => !e.selfOK Γ

/-! ## Soundness -/

@[simp] theorem Base.term_zero (ρ : Env) (v : Val) : (Base.zero).term.denote ρ v = 0 := rfl

theorem Term.iterm_denote (t : Term) (ρ : Env) (v : Val) :
    t.iterm.denote ρ v = t.b.term.denote ρ v + t.off := rfl

theorem Edge.pred_denote (e : Edge) (ρ : Env) (v : Val) :
    e.pred.denote ρ v ↔ e.l.term.denote ρ v ≤ e.r.term.denote ρ v + e.w := Iff.rfl

theorem Goal.pred_denote (g : Goal) (ρ : Env) (v : Val) :
    g.pred.denote ρ v ↔ g.l.term.denote ρ v ≤ g.r.term.denote ρ v + g.c := Iff.rfl

/-- **Chains are sound.** If the edges link `l` to `r` with sum `s`, and each
edge holds, then `l ≤ r + s`. This is the arithmetic every certificate rests
on, and the whole of what the checker checks. -/
theorem chain_sound {ρ : Env} {v : Val} :
    ∀ {l r : Base} {es : List Edge} {s : Int}, chain l r es = some s →
      (∀ e ∈ es, e.pred.denote ρ v) →
      l.term.denote ρ v ≤ r.term.denote ρ v + s
  | l, r, [], s, h, _ => by
    unfold chain at h
    split at h
    · cases h
      subst l
      omega
    · cases h
  | l, r, e :: es, s, h, hes => by
    unfold chain at h
    split at h
    · rename_i hl
      cases hc : chain e.r r es with
      | none => rw [hc] at h; cases h
      | some t =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have he : e.l.term.denote ρ v ≤ e.r.term.denote ρ v + e.w :=
          hes e (List.mem_cons_self ..)
        have ht := chain_sound hc (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
        subst hl
        omega
    · cases h

/-- A goal that a path checks holds wherever the path's edges do. For a
contradiction, no environment satisfies all the edges, so the goal holds
vacuously. -/
theorem Goal.check_sound {ρ : Env} {v : Val} {g : Goal} :
    ∀ {p : Path}, g.check p = true → (∀ e ∈ p.edges, e.pred.denote ρ v) → g.pred.denote ρ v
  | .chain es, h, hp => by
    simp only [Goal.check] at h
    split at h
    · rename_i s hs
      have := chain_sound hs hp
      have hle : s ≤ g.c := of_decide_eq_true h
      show g.l.term.denote ρ v ≤ g.r.term.denote ρ v + g.c
      omega
    · cases h
  | .contra [], h, _ => by simp [Goal.check] at h
  | .contra (e :: es), h, hp => by
    simp only [Goal.check] at h
    split at h
    · rename_i s hs
      have := chain_sound hs hp
      have hlt : s < 0 := of_decide_eq_true h
      exact absurd this (by omega)
    · cases h

theorem checkAll_sound {ρ : Env} {v : Val} :
    ∀ {gs : List Goal} {ps : List Path}, checkAll gs ps = true →
      (∀ p ∈ ps, ∀ e ∈ p.edges, e.pred.denote ρ v) → ∀ g ∈ gs, g.pred.denote ρ v
  | [], [], _, _, _, hg => nomatch hg
  | g :: gs, p :: ps, h, hps, g', hg' => by
    simp only [checkAll, Bool.and_eq_true] at h
    cases hg' with
    | head => exact Goal.check_sound h.1 (hps p (List.mem_cons_self ..))
    | tail _ hm =>
      exact checkAll_sound h.2 (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) g' hm
  | [], _ :: _, h, _, _, _ => by simp [checkAll] at h
  | _ :: _, [], h, _, _, _ => by simp [checkAll] at h

/-- The goals imply the obligation: this is where each kind's queries are
shown to be the right ones. -/
theorem Kind.obl_of_goals {ρ : Env} {v : Val} {k : Kind} {ts : List Term} {gs : List Goal}
    (hgs : k.goals ts = some gs) (h : ∀ g ∈ gs, g.pred.denote ρ v) :
    (k.obl ts).denote ρ v := by
  match k, ts, hgs with
  | .index, [i, n], hgs | .cast, [i, n], hgs =>
    simp only [Kind.goals, Option.some.injEq] at hgs
    subst hgs
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [Goal.pred_denote, Base.term_zero] at h1 h2
    simp only [Kind.obl, Pred.denote, ITerm.denote, Term.iterm]
    constructor <;> omega
  | .bound, [i, n], hgs =>
    simp only [Kind.goals, Option.some.injEq] at hgs
    subst hgs
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [Goal.pred_denote, Base.term_zero] at h1 h2
    simp only [Kind.obl, Pred.denote, ITerm.denote, Term.iterm]
    constructor <;> omega
  | .slice, [lo, hi, n], hgs =>
    simp only [Kind.goals, Option.some.injEq] at hgs
    subst hgs
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [Goal.pred_denote, Base.term_zero] at h1 h2 h3
    simp only [Kind.obl, Pred.denote, ITerm.denote, Term.iterm]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  | .pop, [n], hgs =>
    simp only [Kind.goals, Option.some.injEq] at hgs
    subst hgs
    have h1 := h _ (List.mem_cons_self ..)
    simp only [Goal.pred_denote, Base.term_zero] at h1
    simp only [Kind.obl, Pred.denote, ITerm.denote, Term.iterm]
    omega

/-- `0 ≤ len a` holds of every value: a length is a list's length, and `len`
of anything that is not a slice reads as `0`. -/
theorem Val.len_nonneg : ∀ (v : Val), 0 ≤ v.len
  | .slice xs => Int.natCast_nonneg xs.length
  | .int _ | .bool _ => Int.le_refl 0

theorem wordOf_eq {x : Var} {k : IntTy} {en : Entry} (h : wordOf x en = some k) :
    ∃ p, en = .bind x ⟨.word k, p⟩ := by
  unfold wordOf at h
  split at h
  · split at h
    · rename_i hy
      cases h
      subst hy
      exact ⟨_, rfl⟩
    · cases h
  · cases h

/-- A variable `Γ` binds at a fixed-width type is in that type's range. -/
theorem boundWord_sound {Γ : Ctx} {x : Var} {ok : IntTy → Bool}
    (h : boundWord Γ x ok = true) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    ∃ k, ok k = true ∧ k.min ≤ (ρ x).toInt ∧ (ρ x).toInt ≤ k.max := by
  simp only [boundWord, List.any_eq_true] at h
  obtain ⟨en, hmem, hen⟩ := h
  split at hen
  · rename_i k hk
    obtain ⟨p, rfl⟩ := wordOf_eq hk
    have hb := (Ctx.holds_mem hmem hρ).1
    obtain ⟨n, hn, h1, h2⟩ := Val.hasTy_word.1 hb
    refine ⟨k, hen, ?_, ?_⟩ <;> rw [hn] <;> assumption
  · cases hen

/-- An edge λG proves outright holds in every environment satisfying `Γ`. -/
theorem Edge.selfOK_sound {Γ : Ctx} {e : Edge} (h : e.selfOK Γ = true) {ρ : Env}
    (hρ : Ctx.holds ρ Γ) (v : Val) : e.pred.denote ρ v := by
  obtain ⟨l, r, w, why⟩ := e
  simp only [Edge.pred_denote]
  cases why <;> cases l <;> cases r <;> simp only [Edge.selfOK, Bool.false_eq_true] at h
  case len0.zero.len a =>
    have hw : 0 ≤ w := of_decide_eq_true h
    have := Val.len_nonneg (ρ a)
    simp only [Base.term, ITerm.denote]
    omega
  case idx0.zero.var x | intrange.zero.var x =>
    obtain ⟨k, hk, h1, _⟩ := boundWord_sound h hρ
    have hk : 0 ≤ k.min + w := of_decide_eq_true hk
    simp only [Base.term, ITerm.denote]
    omega
  case intrange.var.zero x =>
    obtain ⟨k, hk, _, h2⟩ := boundWord_sound h hρ
    have hk : k.max ≤ w := of_decide_eq_true hk
    simp only [Base.term, ITerm.denote]
    omega
  case idxb.var.len x a =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    have hw : -1 ≤ w := of_decide_eq_true h.1
    have hb := Ctx.holds_mem h.2 hρ
    simp only [Entry.holds, RType.idx, RType.denote, Pred.denote, ITerm.denote] at hb
    simp only [Base.term, ITerm.denote]
    omega

/-- **The checker is sound.** If it accepts a certificate, and each premise
it does not discharge itself is valid under `Γ`, then the removed check's
obligation is valid under `Γ`: the check could not have failed. -/
theorem Check.sound {Γ : Ctx} {c : Check} (hok : c.ok = true)
    (hprem : ∀ e ∈ c.premises Γ, Valid Γ e.pred) : Valid Γ (c.kind.obl c.terms) := by
  intro ρ hρ
  unfold Check.ok at hok
  split at hok
  · rename_i gs hgs
    apply Kind.obl_of_goals hgs
    apply checkAll_sound hok
    intro p hp e he
    cases hs : e.selfOK Γ with
    | true => exact Edge.selfOK_sound hs hρ _
    | false =>
      exact hprem e (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨p, hp, he⟩, by simp [hs]⟩) ρ hρ
  · cases hok

/-! ## In λG's typing

An index certificate whose terms are a variable `i` and `len a` proves the
indexing rule's obligation `inBounds a i`, so `a[i]` type-checks with no
other proof: the typing derivation the erasure theorems need exists. A cast
certificate proves that `x` already has the index type `u32 in a`, so the
checked cast `x as u32 in a` may become the ascription `x : u32 in a`,
which erasure removes. -/

/-- The index certificate's terms for `a[i]`: `i + 0` and `len a + 0`. -/
def Check.indexOf (a i : Var) (paths : List Path) : Check :=
  ⟨.index, [⟨.var i, 0⟩, ⟨.len a, 0⟩], paths⟩

theorem inBounds_of_obl {Γ : Ctx} {a i : Var} {paths : List Path}
    (h : Valid Γ ((Check.indexOf a i paths).kind.obl (Check.indexOf a i paths).terms)) :
    Valid Γ (inBounds (.var a) (.var i)) := by
  intro ρ hρ
  have := h ρ hρ
  simp only [Check.indexOf, Kind.obl, Pred.denote, Term.iterm, ITerm.denote, Base.term] at this
  simp only [inBounds, Pred.denote, ITerm.denote, Atom.term, Atom.lenTerm]
  obtain ⟨h1, h2⟩ := this
  exact ⟨by omega, by omega⟩

/-- **A certified index is well typed.** If the checker accepts the
certificate of `a[i]`, with `i` of any integer type, and its premises are
valid under `Γ`, then `Δ; Γ ⊢ a[i] : int`. -/
theorem index_typed_of_cert {Δ : Sigs} {Γ : Ctx} {a i : Var} {B : BaseTy} {paths : List Path}
    (ha : AtomTy Γ (.var a) .slice) (hi : AtomTy Γ (.var i) B) (hB : B.isNum = true)
    (hok : (Check.indexOf a i paths).ok = true)
    (hprem : ∀ e ∈ (Check.indexOf a i paths).premises Γ, Valid Γ e.pred) :
    HasType Δ Γ (.index (.var a) (.var i)) (.plain .int) :=
  HasType.index ha hi hB (inBounds_of_obl (Check.sound hok hprem))

/-- The cast certificate's terms for `x as u32 in a`. -/
def Check.castOf (a x : Var) (paths : List Path) : Check :=
  ⟨.cast, [⟨.var x, 0⟩, ⟨.len a, 0⟩], paths⟩

/-- **A certified cast is a subtyping.** If the checker accepts the
certificate of `x as u32 in a`, the `u32` `x` already has type `u32 in a`:
`Γ ⊢ {ν:u32 | ν = x} <: u32 in a`. The certificate proves `0 ≤ x < len a`;
the bound `x < 2^32` is `x`'s type's. -/
theorem cast_sub_of_cert {Γ : Ctx} {a x : Var} {paths : List Path}
    (hok : (Check.castOf a x paths).ok = true)
    (hprem : ∀ e ∈ (Check.castOf a x paths).premises Γ, Valid Γ e.pred) :
    Sub Γ (selfTy (.word .u32) (.var x)) (RType.idx a) := by
  have hv := Check.sound hok hprem
  refine ⟨rfl, fun ρ v hρ hx => ⟨hx.1, ?_⟩⟩
  have := hv ρ hρ
  have hxv : v.toInt = (ρ x).toInt := hx.2
  simp only [Check.castOf, Kind.obl, Pred.denote, Term.iterm, ITerm.denote, Base.term] at this
  simp only [RType.idx, Pred.denote, ITerm.denote]
  obtain ⟨h1, h2⟩ := this
  exact ⟨by omega, by omega⟩

/-- So the checked cast can be replaced by an ascription, which erasure
removes: `Δ; Γ ⊢ (x : u32 in a) : u32 in a`. -/
theorem cast_as_ann_of_cert {Δ : Sigs} {Γ : Ctx} {a x : Var} {paths : List Path}
    (hx : AtomTy Γ (.var x) (.word .u32))
    (hok : (Check.castOf a x paths).ok = true)
    (hprem : ∀ e ∈ (Check.castOf a x paths).premises Γ, Valid Γ e.pred) :
    HasType Δ Γ (.ann (.atom (.var x)) (RType.idx a)) (RType.idx a) :=
  HasType.ann (HasType.sub (HasType.atom hx) (cast_sub_of_cert hok hprem))

end Goose.BCE
