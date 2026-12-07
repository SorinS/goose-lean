import Goose.Ref.Noalias
import Goose.BCE.Cert

/-!
# Bounds-check certificates: the mutation kinds, in the store semantics

A certificate's premises are edges `l ≤ r + w` over bases that name a
variable or a length *at a generation*: the bounds-check analysis opens a
new generation at every write and keeps the old one's facts
(`src/bce.h:17-27`). Three premise classes (docs/bce-certificates.md) are
facts *across* a write, and were trusted because λG had no writes:

* `shift`: `x += c` moves every fact about `x` by `c` (`ShiftCore`, which
  keeps `x`'s generation);
* `bridge`: the old generation of a length (or of a monotone variable) is
  at most the new one after growth, at least it after a shrink
  (`BumpPlace`, `BumpVar`); goosew's push-versioned lengths `l:a#t<n> ≤
  l:a` are the same fact;
* `step`: a counter stepped by one: `old ≤ new ≤ old + 1`.

In the store semantics each is what a typing rule says (Goose/Ref/Typing.lean),
so each is valid in the context the rule gives, whenever the facts it is
derived from were valid before the write. A generation is a ghost: the
rules rename what a write may change to a fresh name, which stands for the
old value. Theorems:

* `valid_rename`: every fact valid before a write, about the renamed
  variables' old values (`Edge.ren`), is valid after it. This is
  "existing facts stay true about the pinned old value".
* `assign_shift`, `assign_step`: after `let t = x + c; x = t`, the `shift`
  of a fact about `x`, and for `c = 1` the `step` edges.
* `push_bridge`, `push_upper`: after `x.push(a)`, `len x₀ ≤ len x` for every
  renamed array, `len x = len x₀ + 1`, and an upper bound on `len x`
  survives; a lower bound does not (Goose/Ref/Examples.lean shows goosew's
  unsound removal going wrong).
* `pop_upper`: after `x.pop()`, an upper bound on `len x` survives.
* `call_bridge`: after a call of a function that only grows, every renamed
  array keeps a bridge.

Each gives the premise as `Valid Γ' e.pred` for the context `Γ'` the rule
gives, so `Check.sound` applies with `Γ'` unchanged: the checker needs no
new kind. What stays trusted is that the compiler's generations are the
ghosts the rules introduce (the write between two generations is the one
the premise's kind says, through a reference whose aliases the rule
renamed), not the arithmetic of carrying a fact across.
-/

namespace Goose.Ref

open Goose.Core Goose.BCE

/-! ## Generations are ghosts -/

/-- A base after renaming. -/
def _root_.Goose.BCE.Base.ren (A : List (Var × Var)) : Base → Base
  | .zero => .zero
  | .var x => .var (gh A x)
  | .len a => .len (gh A a)

/-- An edge about the renamed variables' old values. -/
def _root_.Goose.BCE.Edge.ren (A : List (Var × Var)) (e : Edge) : Edge :=
  ⟨e.l.ren A, e.r.ren A, e.w, e.why⟩

theorem Edge.pred_ren (A : List (Var × Var)) (e : Edge) : e.pred.subst (renameσ A) = (e.ren A).pred := by
  obtain ⟨l, r, w, why⟩ := e
  cases l <;> cases r <;> rfl

/-- **Facts stay true of the old values.** What is valid before a renaming
write is valid after it, about the ghosts. -/
theorem valid_rename {Γ : Ctx} {A : List (Var × Var)} {p : Pred} (h : Valid Γ p) {ρ : Env}
    (hρ : Ctx.holds ρ (Ctx.rename A Γ)) : (p.subst (renameσ A)).denote ρ (.int 0) := by
  have h0 : Ctx.holds (fun w => ρ (gh A w)) Γ :=
    (Ctx.holds_rename (ρn := ρ) (ρ := fun w => ρ (gh A w)) Γ (fun _ _ => rfl)).1 hρ
  rw [Pred.denote_subst]
  exact h _ h0

theorem valid_rename_edge {Γ : Ctx} {A : List (Var × Var)} {e : Edge} (h : Valid Γ e.pred) {ρ : Env}
    (hρ : Ctx.holds ρ (Ctx.rename A Γ)) : (e.ren A).pred.denote ρ (.int 0) := by
  rw [← Edge.pred_ren]; exact valid_rename h hρ

theorem holds_growBridges_mem {ρ : Env} {A : List (Var × Var)} (h : Ctx.holds ρ (growBridges A)) :
    ∀ p ∈ A, (ρ p.2).len ≤ (ρ p.1).len := by
  induction A with
  | nil => intro _ hp; simp at hp
  | cons q A ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem holds_shrinkBridges_mem {ρ : Env} {A : List (Var × Var)} (h : Ctx.holds ρ (shrinkBridges A)) :
    ∀ p ∈ A, (ρ p.1).len ≤ (ρ p.2).len := by
  induction A with
  | nil => intro _ hp; simp at hp
  | cons q A ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

/-! ## `shift` and `step`: `x += c` -/

/-- The context the rules give for `let t = x + c; x = t` on an `int` cell
`x`, from `Γ`: the `let` binds `t = x + c`; the assignment renames `x`
(and what may share its cell) by `A`. -/
def shiftCtx (Ψ : KCtx) (Γ : Ctx) (A : List (Var × Var)) (x t : Var) (c : Int) : Ctx :=
  .bind x (selfTy .int ((Atom.var t).rename A)) :: rebinds (Ψ.set t .plain) A ++
    Ctx.rename A (.bind t (BinOp.resTy .add (.var x) (.int c)) :: Γ)

/-- **`shift` is sound.** After `x += c` (as `let t = x + c; x = t`), a fact
`x ≤ r + w` that was valid before, about a base `r` the write did not
rename, holds as `x ≤ r + (w + c)`. -/
theorem assign_shift {Ψ : KCtx} {Γ : Ctx} {A : List (Var × Var)} {x x₀ t : Var} {c : Int}
    (hnd : (A.map Prod.fst).Nodup) (hx : (x, x₀) ∈ A) (ht : t ∉ A.map Prod.fst)
    {r : Base} (hr : r.ren A = r) {w : Int} {why : Why}
    (he : Valid Γ (Edge.pred ⟨.var x, r, w, why⟩)) :
    Valid (shiftCtx Ψ Γ A x t c) (Edge.pred ⟨.var x, r, w + c, why⟩) := by
  intro ρ hρ
  obtain ⟨hhead, hrest⟩ := hρ
  have hren := ((Ctx.holds_append _ _).1 hrest).2
  obtain ⟨htb, hΓ⟩ := hren
  have hgt : gh A t = t := gh_of_not_mem ht
  have hgx : gh A x = x₀ := gh_of_mem hnd hx
  -- `x` is `t`
  have h1 : (ρ x).toInt = (ρ t).toInt := by
    have := hhead.2
    simp only [selfTy, selfPred, Atom.rename, hgt, Pred.denote, ITerm.denote, Atom.term] at this
    exact this
  -- `t` is the old `x` plus `c`
  have h2 : (ρ t).toInt = (ρ x₀).toInt + c := by
    have := htb.2
    simp only [hgt, RType.subst, BinOp.resTy, Pred.subst, ITerm.subst, renameσ, hgx,
      Atom.term, Pred.denote, ITerm.denote] at this
    exact this
  -- the old fact, about the old `x`
  have h3 := valid_rename_edge (A := A) he hΓ
  have hE : Edge.ren A ⟨.var x, r, w, why⟩ = ⟨.var x₀, r, w, why⟩ := by
    show (⟨(Base.var x).ren A, r.ren A, w, why⟩ : Edge) = _
    rw [hr]; simp [Base.ren, hgx]
  rw [hE] at h3
  simp only [Edge.pred_denote, Base.term, ITerm.denote] at h3
  simp only [Edge.pred_denote, Base.term, ITerm.denote]
  omega

/-- **`step` is sound.** After `x += 1`, the new `x` is between its old
value and one more: the edges `x₀ ≤ x + 0` and `x ≤ x₀ + 1`. -/
theorem assign_step {Ψ : KCtx} {Γ : Ctx} {A : List (Var × Var)} {x x₀ t : Var}
    (hnd : (A.map Prod.fst).Nodup) (hx : (x, x₀) ∈ A) (ht : t ∉ A.map Prod.fst) {why : Why} :
    Valid (shiftCtx Ψ Γ A x t 1) (Edge.pred ⟨.var x₀, .var x, 0, why⟩) ∧
    Valid (shiftCtx Ψ Γ A x t 1) (Edge.pred ⟨.var x, .var x₀, 1, why⟩) := by
  have hgt : gh A t = t := gh_of_not_mem ht
  have hgx : gh A x = x₀ := gh_of_mem hnd hx
  have key : ∀ ρ, Ctx.holds ρ (shiftCtx Ψ Γ A x t 1) → (ρ x).toInt = (ρ x₀).toInt + 1 := by
    intro ρ hρ
    obtain ⟨hhead, hrest⟩ := hρ
    obtain ⟨htb, _⟩ := ((Ctx.holds_append _ _).1 hrest).2
    have h1 := hhead.2
    simp only [selfTy, selfPred, Atom.rename, hgt, Pred.denote, ITerm.denote, Atom.term] at h1
    have h2 := htb.2
    simp only [hgt, RType.subst, BinOp.resTy, Pred.subst, ITerm.subst, renameσ, hgx,
      Atom.term, Pred.denote, ITerm.denote] at h2
    simp only [h1]; exact h2
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_⟩ <;> have := key ρ hρ <;>
    simp only [Edge.pred_denote, Base.term, ITerm.denote] <;> omega

/-! ## `bridge`: growth and shrinking -/

/-- The context the push rule gives. -/
def pushCtx (Ψ : KCtx) (Γ : Ctx) (A : List (Var × Var)) (x : Var) : Ctx :=
  .cond (.eq (.len x) (.add (.len (gh A x)) (.const 1))) :: growBridges A ++ rebinds Ψ A ++ Ctx.rename A Γ

/-- **`bridge` is sound, for `push`.** After `x.push(a)`, every array the
rule renamed is at least as long as before (`len z₀ ≤ len z`, goosew's
`l:a#t<n> ≤ l:a`), and `x` is one longer. -/
theorem push_bridge {Ψ : KCtx} {Γ : Ctx} {A : List (Var × Var)} {x : Var} {why : Why} :
    (∀ p ∈ A, Valid (pushCtx Ψ Γ A x) (Edge.pred ⟨.len p.2, .len p.1, 0, why⟩)) ∧
    Valid (pushCtx Ψ Γ A x) (.eq (.len x) (.add (.len (gh A x)) (.const 1))) := by
  refine ⟨fun p hp ρ hρ => ?_, fun ρ hρ => hρ.1⟩
  have hb := ((Ctx.holds_append _ _).1 ((Ctx.holds_append _ _).1 hρ.2).1).1
  have := holds_growBridges_mem hb p hp
  simp only [Edge.pred_denote, Base.term, ITerm.denote]
  omega

/-- **An upper bound on a length survives a `push`.** A fact `l ≤ len x + w`
valid before, about a base `l` the push did not rename, holds after. (A
lower bound does not: the length grew.) -/
theorem push_upper {Ψ : KCtx} {Γ : Ctx} {A : List (Var × Var)} {x x₀ : Var}
    (hnd : (A.map Prod.fst).Nodup) (hx : (x, x₀) ∈ A) {l : Base} (hl : l.ren A = l) {w : Int}
    {why : Why} (he : Valid Γ (Edge.pred ⟨l, .len x, w, why⟩)) :
    Valid (pushCtx Ψ Γ A x) (Edge.pred ⟨l, .len x, w, why⟩) := by
  intro ρ hρ
  have hgx : gh A x = x₀ := gh_of_mem hnd hx
  have hparts := (Ctx.holds_append _ _).1 hρ.2
  have hb := holds_growBridges_mem ((Ctx.holds_append _ _).1 hparts.1).1 _ hx
  have h3 := valid_rename_edge (A := A) he hparts.2
  have hE : Edge.ren A ⟨l, .len x, w, why⟩ = ⟨l, .len x₀, w, why⟩ := by
    show (⟨l.ren A, (Base.len x).ren A, w, why⟩ : Edge) = _
    rw [hl]; simp [Base.ren, hgx]
  rw [hE] at h3
  simp only [Edge.pred_denote, Base.term, ITerm.denote] at h3
  simp only at hb
  simp only [Edge.pred_denote, Base.term, ITerm.denote]
  omega

/-- The context the pop rule gives. -/
def popCtx (Ψ : KCtx) (Γ : Ctx) (A : List (Var × Var)) (y x : Var) : Ctx :=
  .bind y (.plain .int) :: .cond (.eq (.add (.len x) (.const 1)) (.len (gh A x))) ::
    shrinkBridges A ++ rebinds Ψ A ++ Ctx.rename A Γ

/-- **`bridge` is sound, for a shrink.** After `x.pop()`, every renamed array
is at most as long as before, and an upper bound on `len x` survives. -/
theorem pop_upper {Ψ : KCtx} {Γ : Ctx} {A : List (Var × Var)} {x x₀ y : Var}
    (hnd : (A.map Prod.fst).Nodup) (hx : (x, x₀) ∈ A) {r : Base} (hr : r.ren A = r) {w : Int}
    {why : Why} (he : Valid Γ (Edge.pred ⟨.len x, r, w, why⟩)) :
    (∀ p ∈ A, Valid (popCtx Ψ Γ A y x) (Edge.pred ⟨.len p.1, .len p.2, 0, why⟩)) ∧
    Valid (popCtx Ψ Γ A y x) (Edge.pred ⟨.len x, r, w, why⟩) := by
  have hgx : gh A x = x₀ := gh_of_mem hnd hx
  refine ⟨fun p hp ρ hρ => ?_, fun ρ hρ => ?_⟩
  · have hparts := (Ctx.holds_append _ _).1 hρ.2.2
    have := holds_shrinkBridges_mem ((Ctx.holds_append _ _).1 hparts.1).1 p hp
    simp only [Edge.pred_denote, Base.term, ITerm.denote]
    omega
  · have hlen := hρ.2.1
    have hparts := (Ctx.holds_append _ _).1 hρ.2.2
    have h3 := valid_rename_edge (A := A) he hparts.2
    have hE : Edge.ren A ⟨.len x, r, w, why⟩ = ⟨.len x₀, r, w, why⟩ := by
      show (⟨(Base.len x).ren A, r.ren A, w, why⟩ : Edge) = _
      rw [hr]; simp [Base.ren, hgx]
    rw [hE] at h3
    simp only [Edge.pred_denote, Base.term, ITerm.denote] at h3
    simp only [Entry.holds, hgx, Pred.denote, ITerm.denote] at hlen
    simp only [Edge.pred_denote, Base.term, ITerm.denote]
    omega

/-- **`bridge` is sound, for a call that only grows.** After a call of a
function whose modes are at most `grow`, every array the rule renamed is at
least as long as before. -/
theorem call_bridge {d : FnDef} (hd : d.growOnly = true) {Ψ : KCtx} {Γ : Ctx}
    {A : List (Var × Var)} {x : Var} {T : RType} {why : Why} :
    ∀ p ∈ A, Valid (.bind x T :: callBridges d A ++ rebinds Ψ A ++ Ctx.rename A Γ)
      (Edge.pred ⟨.len p.2, .len p.1, 0, why⟩) := by
  intro p hp ρ hρ
  have hparts := (Ctx.holds_append _ _).1 hρ.2
  have hb := ((Ctx.holds_append _ _).1 hparts.1).1
  simp only [callBridges, hd, ite_true] at hb
  have := holds_growBridges_mem hb p hp
  simp only [Edge.pred_denote, Base.term, ITerm.denote]
  omega

/-! ## The contexts are the rules' -/

/-- The push rule gives `pushCtx`. -/
theorem push_rule_ctx {Δ₀ : Sigs} {P : Prog} {fr : FnDef} {Ψ : KCtx} {Γ : Ctx} {x : Var} {a : Atom}
    {R : List Root} {rb : Bool} {A : List (Var × Var)} (hx : Ψ x = some ⟨.arr, R, rb⟩)
    (hperm : R.all (Root.permits fr.modes fr.gmode .grow) = true) (ha : AtomTy Γ a .int)
    (hin : a.inDom Ψ) (hxA : x ∈ A.map Prod.fst)
    (hcov : Covers Ψ A (fun i => i.kind = .arr ∧ rootsApart i.roots R = false))
    (hg : GhostsOK Ψ Γ fr.pnames A) : STy Δ₀ P fr Ψ Γ (.push x a) Ψ (pushCtx Ψ Γ A x) :=
  .push hx hperm ha hin hxA hcov hg

/-- The pop rule gives `popCtx`. -/
theorem pop_rule_ctx {Δ₀ : Sigs} {P : Prog} {fr : FnDef} {Ψ : KCtx} {Γ : Ctx} {y x : Var}
    {R : List Root} {rb : Bool} {A : List (Var × Var)} (hx : Ψ x = some ⟨.arr, R, rb⟩)
    (hperm : R.all (Root.permits fr.modes fr.gmode .any) = true)
    (hne : Valid Γ (.lt (.const 0) (.len x))) (hy : Fresh Ψ Γ fr y) (hyA : y ∉ A.map Prod.snd)
    (hxA : x ∈ A.map Prod.fst)
    (hcov : Covers Ψ A (fun i => i.kind = .arr ∧ rootsApart i.roots R = false))
    (hg : GhostsOK Ψ Γ fr.pnames A) : STy Δ₀ P fr Ψ Γ (.pop y x) (Ψ.set y .plain) (popCtx Ψ Γ A y x) :=
  .pop hx hperm hne hy hyA hxA hcov hg

/-- `let t = x + c; x = t` gives `shiftCtx`: the `let` rule, then the
assignment rule with `x`'s cell renamed by `A`. -/
theorem shift_rule_ctx {Δ₀ : Sigs} {P : Prog} {fr : FnDef} {Ψ : KCtx} {Γ : Ctx} {x t : Var} {c : Int}
    {R : List Root} {rb : Bool} {A : List (Var × Var)} (hx : Ψ x = some ⟨.cell .int, R, rb⟩)
    (hxΓ : Entry.bind x ⟨.int, Pred.tt⟩ ∈ Γ) (ht : Fresh Ψ Γ fr t) (htx : t ≠ x)
    (hperm : R.all (Root.permits fr.modes fr.gmode .any) = true) (hxA : x ∈ A.map Prod.fst)
    (hcov : Covers (Ψ.set t .plain) A (fun i => i.kind = .cell .int ∧ rootsApart i.roots R = false))
    (hg : GhostsOK (Ψ.set t .plain) (.bind t (BinOp.resTy .add (.var x) (.int c)) :: Γ) fr.pnames A) :
    STy Δ₀ P fr Ψ Γ (.seq (.let_ t (.binop .add (.var x) (.int c))) (.assign x (.var t)))
      (Ψ.set t .plain) (shiftCtx Ψ Γ A x t c) := by
  refine .seq (.let_ ht (.binop (.var hxΓ) .int (fun _ _ => trivial)) rfl ?_ ?_) ?_
  · simp [BinOp.resTy, RType.fv, Pred.fv, ITerm.fv, Atom.term, htx]
  · intro z hz
    simp [Expr.fvs, Atom.fvs] at hz
    subst hz; simp [hx]
  · have hx' : (Ψ.set t .plain) x = some ⟨.cell .int, R, rb⟩ := by
      rw [KCtx.set_other _ _ (Ne.symm htx)]; exact hx
    exact .assign hx' hperm (.var (T := BinOp.resTy .add (.var x) (.int c)) List.mem_cons_self)
      (by simp [Atom.inDom]) hxA hcov hg

/-! ## Into the checker -/

/-- **A certificate across a write.** This is `Check.sound` itself, read for
the context a write's typing rule gives: if each premise of an accepted
certificate is valid there (a `shift`, `bridge` or `step` edge by the
theorems above, any other premise directly), the removed check's
obligation is valid there. The checker needs no new kind. -/
theorem Check.sound_after {Γ' : Ctx} {c : Check} (hok : c.ok = true)
    (hprem : ∀ e ∈ c.premises Γ', Valid Γ' e.pred) : Valid Γ' (c.kind.obl c.terms) :=
  Check.sound hok hprem

end Goose.Ref
