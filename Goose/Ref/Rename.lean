import Goose.Ref.Typing

/-!
# λG with a store: congruence and renaming

Two kinds of lemma the soundness proof rests on.

* **Congruence.** A λG expression's checked evaluation, a predicate's
  denotation and a context's truth depend only on the variables they
  mention (`Expr.eval_congr`, `Ctx.holds_congr`), and a predicate sees a
  value only through its integer, its boolean, its length and its base
  type (`Val.Same`, `Ctx.holds_same`): so an element write changes no
  refinement.
* **Renaming.** If a write changes the views of the variables `A` renames
  and of no other variable in scope, then the old context, renamed, holds
  of the new view once each ghost stands for its variable's old view
  (`holds_rename`). This is the generations argument.
-/

namespace Goose.Ref

open Goose.Core

/-! ## Basic facts -/

/-- Membership in a list of variables, decided from `String`'s decidable
equality: the library's instance goes through `LawfulBEq` and so through
`Classical.choice`. -/
def memDec (y : Var) : (l : List Var) → Decidable (y ∈ l)
  | [] => isFalse (List.not_mem_nil)
  | x :: l =>
    if h : y = x then isTrue (h ▸ List.mem_cons_self ..)
    else match memDec y l with
      | isTrue h' => isTrue (List.mem_cons_of_mem _ h')
      | isFalse h' => isFalse (fun hm => (List.mem_cons.mp hm).elim h h')

@[simp] theorem REnv.set_same (ρ : REnv) (x : Var) (r : RVal) : ρ.set x r x = r := by
  simp [REnv.set]

theorem REnv.set_other (ρ : REnv) {x y : Var} (r : RVal) (h : y ≠ x) : ρ.set x r y = ρ y := by
  simp [REnv.set, h]

@[simp] theorem Store.set_same (σ : Store) (ℓ : Loc) (o : Obj) : σ.set ℓ o ℓ = some o := by
  simp [Store.set]

theorem Store.set_other (σ : Store) {ℓ l : Loc} (o : Obj) (h : l ≠ ℓ) : σ.set ℓ o l = σ l := by
  simp [Store.set, h]

@[simp] theorem KCtx.set_same (Ψ : KCtx) (x : Var) (i : VInfo) : Ψ.set x i x = some i := by
  simp [KCtx.set]

theorem KCtx.set_other (Ψ : KCtx) {x y : Var} (i : VInfo) (h : y ≠ x) : Ψ.set x i y = Ψ y := by
  simp [KCtx.set, h]

theorem viewEnv_set_val (σ : Store) (ρ : REnv) (x : Var) (v : Val) :
    viewEnv σ (ρ.set x (.val v)) = (viewEnv σ ρ).set x v := by
  funext y
  by_cases h : y = x
  · subst h; simp [viewEnv, RVal.view, Env.set]
  · simp [viewEnv, REnv.set, Env.set, h]

theorem viewEnv_set_ref (σ : Store) (ρ : REnv) (x : Var) (ℓ : Loc) :
    viewEnv σ (ρ.set x (.ref ℓ)) = (viewEnv σ ρ).set x ((RVal.ref ℓ).view σ) := by
  funext y
  by_cases h : y = x
  · subst h; simp [viewEnv, Env.set]
  · simp [viewEnv, REnv.set, Env.set, h]

/-! ## Congruence -/

theorem Atom.eval_congr {ρ₁ ρ₂ : Env} :
    ∀ (a : Atom), (∀ y ∈ a.fvs, ρ₁ y = ρ₂ y) → a.eval ρ₁ = a.eval ρ₂
  | .var x, h => h x (by simp [Atom.fvs])
  | .int _, _ => rfl
  | .bool _, _ => rfl

theorem RType.denote_congr {ρ₁ ρ₂ : Env} {v : Val} (T : RType) (h : ∀ y ∈ T.fv, ρ₁ y = ρ₂ y) :
    T.denote ρ₁ v ↔ T.denote ρ₂ v := by
  unfold RType.denote
  rw [Pred.denote_congr T.pred h]

theorem Entry.holds_congr {ρ₁ ρ₂ : Env} : ∀ (e : Entry), (∀ y ∈ e.fv, ρ₁ y = ρ₂ y) →
    (e.holds ρ₁ ↔ e.holds ρ₂)
  | .bind x T, h => by
    simp only [Entry.holds]
    rw [h x (by simp [Entry.fv])]
    exact RType.denote_congr T (fun y hy => h y (by simp [Entry.fv, hy]))
  | .cond p, h => by
    simp only [Entry.holds]
    exact Pred.denote_congr p h

theorem Ctx.holds_congr {ρ₁ ρ₂ : Env} : ∀ (Γ : Ctx), (∀ y ∈ Ctx.fv Γ, ρ₁ y = ρ₂ y) →
    (Ctx.holds ρ₁ Γ ↔ Ctx.holds ρ₂ Γ)
  | [], _ => Iff.rfl
  | e :: Γ, h => by
    simp only [Ctx.holds]
    rw [Entry.holds_congr e (fun y hy => h y (by simp [Ctx.fv, hy])),
      Ctx.holds_congr Γ (fun y hy => h y (by simp [Ctx.fv, hy]))]

theorem castTo_congr {ρ₁ ρ₂ : Env} (T : RType) (v : Val) (h : ∀ y ∈ T.fv, ρ₁ y = ρ₂ y) :
    castTo T ρ₁ v = castTo T ρ₂ v := by
  unfold castTo
  by_cases h1 : T.denote ρ₁ v
  · have h2 := (RType.denote_congr T h).1 h1
    simp only [h1, h2, ite_true]
  · have h2 : ¬ T.denote ρ₂ v := fun h2 => h1 ((RType.denote_congr T h).2 h2)
    simp only [h1, h2, ite_false]

/-- A λG expression's checked evaluation reads only its free variables. -/
theorem Expr.eval_congr (φ : FEnv) :
    ∀ (e : Expr) {ρ₁ ρ₂ : Env}, (∀ y ∈ e.fvs, ρ₁ y = ρ₂ y) → e.eval φ ρ₁ = e.eval φ ρ₂
  | .atom a, _, _, h => by
    simp only [Expr.eval]; rw [Atom.eval_congr a h]
  | .binop _ a b, _, _, h => by
    simp only [Expr.eval, Expr.fvs] at h ⊢
    rw [Atom.eval_congr a (fun y hy => h y (List.mem_append_left _ hy)),
      Atom.eval_congr b (fun y hy => h y (List.mem_append_right _ hy))]
  | .wbinop _ _ a b, _, _, h => by
    simp only [Expr.eval, Expr.fvs] at h ⊢
    rw [Atom.eval_congr a (fun y hy => h y (List.mem_append_left _ hy)),
      Atom.eval_congr b (fun y hy => h y (List.mem_append_right _ hy))]
  | .let_ x e₁ e₂, ρ₁, ρ₂, h => by
    simp only [Expr.eval]
    simp only [Expr.fvs] at h
    rw [Expr.eval_congr φ e₁ (fun y hy => h y (List.mem_append_left _ hy))]
    cases e₁.eval φ ρ₂ with
    | val v =>
      apply Expr.eval_congr φ e₂
      intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [Env.set]
      · simp only [Env.set, hyx, ite_false]
        exact h y (List.mem_append_right _ (List.mem_filter.mpr ⟨hy, by simp [hyx]⟩))
    | abort => rfl
    | wrong => rfl
  | .ite c e₁ e₂, _, _, h => by
    simp only [Expr.eval]
    simp only [Expr.fvs, List.mem_append] at h
    rw [Atom.eval_congr c (fun y hy => h y (Or.inl (Or.inl hy))),
      Expr.eval_congr φ e₁ (fun y hy => h y (Or.inl (Or.inr hy))),
      Expr.eval_congr φ e₂ (fun y hy => h y (Or.inr hy))]
  | .guard c e₁ e₂, _, _, h => by
    simp only [Expr.eval]
    simp only [Expr.fvs, List.mem_append] at h
    rw [Atom.eval_congr c (fun y hy => h y (Or.inl (Or.inl hy))),
      Expr.eval_congr φ e₁ (fun y hy => h y (Or.inl (Or.inr hy))),
      Expr.eval_congr φ e₂ (fun y hy => h y (Or.inr hy))]
  | .ann e T, ρ₁, ρ₂, h => by
    simp only [Expr.eval]
    simp only [Expr.fvs, List.mem_append] at h
    rw [Expr.eval_congr φ e (fun y hy => h y (Or.inl hy))]
    cases e.eval φ ρ₂ with
    | val v =>
      have hT := RType.denote_congr (v := v) T (fun y hy => h y (Or.inr hy))
      by_cases h1 : T.denote ρ₁ v
      · simp only [h1, hT.1 h1, ite_true]
      · have h2 : ¬ T.denote ρ₂ v := fun h2 => h1 (hT.2 h2)
        simp only [h1, h2, ite_false]
    | abort => rfl
    | wrong => rfl
  | .call f args, ρ₁, ρ₂, h => by
    simp only [Expr.eval]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact Atom.eval_congr a (fun y hy => h y (List.mem_flatMap.mpr ⟨a, ha, hy⟩))
  | .len a, _, _, h => by
    simp only [Expr.eval]; rw [Atom.eval_congr a h]
  | .index a i, _, _, h => by
    simp only [Expr.eval, Expr.fvs] at h ⊢
    rw [Atom.eval_congr a (fun y hy => h y (List.mem_append_left _ hy)),
      Atom.eval_congr i (fun y hy => h y (List.mem_append_right _ hy))]
  | .cast a T, ρ₁, ρ₂, h => by
    simp only [Expr.eval, Expr.fvs] at h ⊢
    rw [Atom.eval_congr a (fun y hy => h y (List.mem_append_left _ hy))]
    exact castTo_congr T _ (fun y hy => h y (List.mem_append_right _ hy))

/-! ## What a predicate sees of a value -/

/-- Two values a refinement cannot tell apart: the same integer, boolean and
length, and the same base types. An array before and after an element
write is one such pair. -/
def _root_.Goose.Core.Val.Same (v w : Val) : Prop :=
  v.toInt = w.toInt ∧ v.toBool = w.toBool ∧ v.len = w.len ∧ ∀ B, v.hasTy B = w.hasTy B

theorem _root_.Goose.Core.Val.Same.refl (v : Val) : v.Same v := ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem ITerm.denote_same {ρ₁ ρ₂ : Env} {v₁ v₂ : Val} (hρ : ∀ y, (ρ₁ y).Same (ρ₂ y))
    (hv : v₁.Same v₂) : ∀ (t : ITerm), t.denote ρ₁ v₁ = t.denote ρ₂ v₂
  | .const _ => rfl
  | .var x => (hρ x).1
  | .vv => hv.1
  | .add a b => by simp only [ITerm.denote]; rw [ITerm.denote_same hρ hv a, ITerm.denote_same hρ hv b]
  | .sub a b => by simp only [ITerm.denote]; rw [ITerm.denote_same hρ hv a, ITerm.denote_same hρ hv b]
  | .mulc _ a => by simp only [ITerm.denote]; rw [ITerm.denote_same hρ hv a]
  | .mul a b => by simp only [ITerm.denote]; rw [ITerm.denote_same hρ hv a, ITerm.denote_same hρ hv b]
  | .modc _ a => by simp only [ITerm.denote]; rw [ITerm.denote_same hρ hv a]
  | .len x => (hρ x).2.2.1
  | .lenvv => hv.2.2.1

theorem Pred.denote_same {ρ₁ ρ₂ : Env} {v₁ v₂ : Val} (hρ : ∀ y, (ρ₁ y).Same (ρ₂ y))
    (hv : v₁.Same v₂) : ∀ (p : Pred), p.denote ρ₁ v₁ ↔ p.denote ρ₂ v₂
  | .tt => Iff.rfl
  | .ff => Iff.rfl
  | .bvar x => by simp only [Pred.denote]; rw [(hρ x).2.1]
  | .bvv => by simp only [Pred.denote]; rw [hv.2.1]
  | .eq a b => by
    simp only [Pred.denote]; rw [ITerm.denote_same hρ hv a, ITerm.denote_same hρ hv b]
  | .lt a b => by
    simp only [Pred.denote]; rw [ITerm.denote_same hρ hv a, ITerm.denote_same hρ hv b]
  | .le a b => by
    simp only [Pred.denote]; rw [ITerm.denote_same hρ hv a, ITerm.denote_same hρ hv b]
  | .and p q => by
    simp only [Pred.denote]; rw [Pred.denote_same hρ hv p, Pred.denote_same hρ hv q]
  | .or p q => by
    simp only [Pred.denote]; rw [Pred.denote_same hρ hv p, Pred.denote_same hρ hv q]
  | .not p => by
    simp only [Pred.denote]; rw [Pred.denote_same hρ hv p]

theorem Ctx.holds_same {ρ₁ ρ₂ : Env} (hρ : ∀ y, (ρ₁ y).Same (ρ₂ y)) :
    ∀ (Γ : Ctx), Ctx.holds ρ₁ Γ → Ctx.holds ρ₂ Γ
  | [], _ => trivial
  | .bind x T :: Γ, ⟨h1, h2⟩ => by
    refine ⟨?_, Ctx.holds_same hρ Γ h2⟩
    show T.denote ρ₂ (ρ₂ x)
    have h1 : T.denote ρ₁ (ρ₁ x) := h1
    unfold RType.denote at h1 ⊢
    rw [← (hρ x).2.2.2 T.base, ← Pred.denote_same hρ (hρ x) T.pred]
    exact h1
  | .cond p :: Γ, ⟨h1, h2⟩ =>
    ⟨(Pred.denote_same hρ (Val.Same.refl _) p).1 h1, Ctx.holds_same hρ Γ h2⟩

/-! ## The state typing's view of contexts -/

/-- `Holds Ψ Γ E`: some valuation agrees with the view `E` on the variables
in scope and satisfies `Γ`. Ghosts, and variables no longer in scope, are
existential. -/
def Holds (Ψ : KCtx) (Γ : Ctx) (E : Env) : Prop :=
  ∃ ρ, (∀ z, (Ψ z).isSome = true → ρ z = E z) ∧ Ctx.holds ρ Γ

theorem Holds.of_le {Ψ Ψ' : KCtx} {Γ Γ' : Ctx} {E : Env} (hle : CtxLE Ψ Γ Ψ' Γ')
    (h : Holds Ψ Γ E) : Holds Ψ' Γ' E := by
  obtain ⟨ρ, hag, hρ⟩ := h
  obtain ⟨ρ', hag', hρ'⟩ := hle.ent ρ hρ
  refine ⟨ρ', fun z hz => ?_, hρ'⟩
  rw [hag' z hz]
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hz
  obtain ⟨i, hi, _⟩ := hle.dom z i' hi'
  exact hag z (by rw [hi]; rfl)

theorem CtxLE.refl (Ψ : KCtx) (Γ : Ctx) : CtxLE Ψ Γ Ψ Γ :=
  ⟨fun _ i' h => ⟨i', h, rfl, rfl, fun _ hr => hr⟩, fun ρ h => ⟨ρ, fun _ _ => rfl, h⟩⟩

theorem CtxLE.trans {Ψ₁ Ψ₂ Ψ₃ : KCtx} {Γ₁ Γ₂ Γ₃ : Ctx} (h₁ : CtxLE Ψ₁ Γ₁ Ψ₂ Γ₂)
    (h₂ : CtxLE Ψ₂ Γ₂ Ψ₃ Γ₃) : CtxLE Ψ₁ Γ₁ Ψ₃ Γ₃ := by
  refine ⟨fun z i₃ h3 => ?_, fun ρ h => ?_⟩
  · obtain ⟨i₂, h2, hk2, hr2, hroots2⟩ := h₂.dom z i₃ h3
    obtain ⟨i₁, h1, hk1, hr1, hroots1⟩ := h₁.dom z i₂ h2
    exact ⟨i₁, h1, hk1.trans hk2, hr1.trans hr2, fun r hr => hroots2 r (hroots1 r hr)⟩
  · obtain ⟨ρ₂, hag2, hρ₂⟩ := h₁.ent ρ h
    obtain ⟨ρ₃, hag3, hρ₃⟩ := h₂.ent ρ₂ hρ₂
    refine ⟨ρ₃, fun z hz => ?_, hρ₃⟩
    rw [hag3 z hz]
    obtain ⟨i₃, h3⟩ := Option.isSome_iff_exists.mp hz
    obtain ⟨i₂, h2, _⟩ := h₂.dom z i₃ h3
    exact hag2 z (by rw [h2]; rfl)

/-! ## Renaming -/

theorem lookupD_mem {β : Type} (d : β) :
    ∀ (l : List (Var × β)) (y : Var), lookupD d l y = d ∨ (y, lookupD d l y) ∈ l
  | [], _ => Or.inl rfl
  | (x, b) :: l, y => by
    simp only [lookupD]
    by_cases h : y = x
    · subst h; simp
    · simp only [h, ite_false]
      rcases lookupD_mem d l y with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')

theorem lookupD_not_mem {β : Type} (d : β) :
    ∀ (l : List (Var × β)) (y : Var), y ∉ l.map Prod.fst → lookupD d l y = d
  | [], _, _ => rfl
  | (x, b) :: l, y, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [lookupD, h.1, ite_false]
    exact lookupD_not_mem d l y h.2

theorem gh_of_not_mem {A : List (Var × Var)} {z : Var} (h : z ∉ A.map Prod.fst) : gh A z = z := by
  unfold gh
  -- `lookupD z A z` with `z` absent is the default, `z`.
  exact lookupD_not_mem z A z h

theorem gh_of_mem {A : List (Var × Var)} {z z₀ : Var} (hnd : (A.map Prod.fst).Nodup)
    (h : (z, z₀) ∈ A) : gh A z = z₀ :=
  lookupD_zip_nodup' hnd h
where
  lookupD_zip_nodup' : ∀ {A : List (Var × Var)} {z z₀ : Var}, (A.map Prod.fst).Nodup →
      (z, z₀) ∈ A → lookupD z A z = z₀
    | [], _, _, _, h => by simp at h
    | (x, b) :: A, z, z₀, hnd, h => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [lookupD]
      rcases List.mem_cons.mp h with h | h
      · cases h; simp
      · have hne : z ≠ x := fun he => hnd.1 (he ▸ List.mem_map_of_mem (f := Prod.fst) h)
        simp only [hne, ite_false]
        exact lookupD_zip_nodup' hnd.2 h

/-- The variable a ghost stands for. -/
def ghostOf : List (Var × Var) → Var → Option Var
  | [], _ => none
  | (z, z₀) :: A, w => if w = z₀ then some z else ghostOf A w

theorem ghostOf_mem {A : List (Var × Var)} {z z₀ : Var} (hnd : (A.map Prod.snd).Nodup)
    (h : (z, z₀) ∈ A) : ghostOf A z₀ = some z := by
  induction A with
  | nil => simp at h
  | cons p A ih =>
    obtain ⟨x, b⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [ghostOf]
    rcases List.mem_cons.mp h with h | h
    · cases h; simp
    · have hne : z₀ ≠ b := fun he => hnd.1 (he ▸ List.mem_map_of_mem (f := Prod.snd) h)
      simp only [hne, ite_false]
      exact ih hnd.2 h

theorem ghostOf_none {A : List (Var × Var)} {w : Var} (h : w ∉ A.map Prod.snd) :
    ghostOf A w = none := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨x, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [ghostOf, h.1, ite_false]
    exact ih h.2

/-- The valuation after a write: each ghost is its variable's old view,
each variable in scope its new view, anything else as before. -/
def renameEnv (A : List (Var × Var)) (Ψ : KCtx) (ρ E E' : Env) : Env := fun w =>
  match ghostOf A w with
  | some z => E z
  | none => if (Ψ w).isSome then E' w else ρ w

theorem Ctx.fv_rename_sub {A : List (Var × Var)} :
    ∀ {Γ : Ctx} {w : Var}, w ∈ Ctx.fv (Ctx.rename A Γ) → ∃ y ∈ Ctx.fv Γ, gh A y = w
  | [], _, h => by simp [Ctx.rename, Ctx.fv] at h
  | e :: Γ, w, h => by
    simp only [Ctx.rename, List.map_cons, Ctx.fv, List.mem_append] at h
    rcases h with h | h
    · -- in the entry
      have key : ∀ p : Pred, w ∈ (p.subst (renameσ A)).fv → ∃ y ∈ p.fv, gh A y = w := by
        intro p
        induction p with
        | tt | ff | bvv => intro h; simp [Pred.subst, Pred.fv] at h
        | bvar x => intro h; simp [Pred.subst, renameσ, Atom.pred, Pred.fv] at h; exact ⟨x, by simp [Pred.fv], h.symm⟩
        | eq a b | lt a b | le a b =>
          intro h
          have tkey : ∀ t : ITerm, w ∈ (t.subst (renameσ A)).fv → ∃ y ∈ t.fv, gh A y = w := by
            intro t
            induction t with
            | const _ | vv | lenvv => intro h; simp [ITerm.subst, ITerm.fv] at h
            | var x | len x =>
              intro h
              simp [ITerm.subst, renameσ, Atom.term, Atom.lenTerm, ITerm.fv] at h
              exact ⟨x, by simp [ITerm.fv], h.symm⟩
            | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
              intro h
              simp only [ITerm.subst, ITerm.fv, List.mem_append] at h
              rcases h with h | h
              · obtain ⟨y, hy, he⟩ := iha h; exact ⟨y, by simp [ITerm.fv, hy], he⟩
              · obtain ⟨y, hy, he⟩ := ihb h; exact ⟨y, by simp [ITerm.fv, hy], he⟩
            | mulc _ a iha | modc _ a iha =>
              intro h
              simp only [ITerm.subst, ITerm.fv] at h
              obtain ⟨y, hy, he⟩ := iha h; exact ⟨y, by simp [ITerm.fv, hy], he⟩
          simp only [Pred.subst, Pred.fv, List.mem_append] at h
          rcases h with h | h
          · obtain ⟨y, hy, he⟩ := tkey a h; exact ⟨y, by simp [Pred.fv, hy], he⟩
          · obtain ⟨y, hy, he⟩ := tkey b h; exact ⟨y, by simp [Pred.fv, hy], he⟩
        | and p q ihp ihq | or p q ihp ihq =>
          intro h
          simp only [Pred.subst, Pred.fv, List.mem_append] at h
          rcases h with h | h
          · obtain ⟨y, hy, he⟩ := ihp h; exact ⟨y, by simp [Pred.fv, hy], he⟩
          · obtain ⟨y, hy, he⟩ := ihq h; exact ⟨y, by simp [Pred.fv, hy], he⟩
        | not p ihp =>
          intro h
          simp only [Pred.subst, Pred.fv] at h
          obtain ⟨y, hy, he⟩ := ihp h; exact ⟨y, by simp [Pred.fv, hy], he⟩
      cases e with
      | bind z T =>
        simp only [Entry.rename, Entry.fv, List.mem_cons] at h
        rcases h with h | h
        · exact ⟨z, by simp [Ctx.fv, Entry.fv], h.symm⟩
        · obtain ⟨y, hy, he⟩ := key T.pred h
          exact ⟨y, by simp [Ctx.fv, Entry.fv, RType.fv, hy], he⟩
      | cond p =>
        simp only [Entry.rename, Entry.fv] at h
        obtain ⟨y, hy, he⟩ := key p h
        exact ⟨y, by simp [Ctx.fv, Entry.fv, hy], he⟩
    · obtain ⟨y, hy, he⟩ := Ctx.fv_rename_sub h
      exact ⟨y, by simp [Ctx.fv, hy], he⟩

theorem Entry.holds_rename {A : List (Var × Var)} {ρ ρn : Env} :
    ∀ (e : Entry), (∀ y ∈ e.fv, ρn (gh A y) = ρ y) → (Entry.holds ρn (e.rename A) ↔ e.holds ρ)
  | .bind z T, h => by
    simp only [Entry.rename, Entry.holds, RType.denote_subst]
    rw [h z (by simp [Entry.fv])]
    apply RType.denote_congr
    intro y hy
    exact h y (by simp [Entry.fv, RType.fv] at hy ⊢; exact Or.inr hy)
  | .cond p, h => by
    simp only [Entry.rename, Entry.holds, Pred.denote_subst]
    apply Pred.denote_congr
    intro y hy
    exact h y hy

theorem Ctx.holds_rename {A : List (Var × Var)} {ρ ρn : Env} :
    ∀ (Γ : Ctx), (∀ y ∈ Ctx.fv Γ, ρn (gh A y) = ρ y) → (Ctx.holds ρn (Ctx.rename A Γ) ↔ Ctx.holds ρ Γ)
  | [], _ => Iff.rfl
  | e :: Γ, h =>
    and_congr (Entry.holds_rename e (fun y hy => h y (by simp [Ctx.fv, hy])))
      (Ctx.holds_rename Γ (fun y hy => h y (by simp [Ctx.fv, hy])))

/-- **Renaming.** Suppose `ρ` agrees with the old view `E` on the variables
in scope and satisfies `Γ`, and the new view `E'` differs from `E` only on
variables that `A` renames. Then `renameEnv` agrees with `E'` in scope,
gives each ghost its variable's old view, and satisfies `Γ` renamed. -/
theorem holds_rename {Ψ : KCtx} {Γ : Ctx} {pn : List Var} {A : List (Var × Var)} {ρ E E' : Env}
    (hag : ∀ z, (Ψ z).isSome = true → ρ z = E z) (hρ : Ctx.holds ρ Γ) (hg : GhostsOK Ψ Γ pn A)
    (hun : ∀ z, (Ψ z).isSome = true → z ∉ A.map Prod.fst → E' z = E z) :
    (∀ z, (Ψ z).isSome = true → renameEnv A Ψ ρ E E' z = E' z) ∧
    (∀ p ∈ A, renameEnv A Ψ ρ E E' p.2 = E p.1) ∧
    Ctx.holds (renameEnv A Ψ ρ E E') (Ctx.rename A Γ) := by
  have hnotg : ∀ z, (Ψ z).isSome = true → ghostOf A z = none := by
    intro z hz
    apply ghostOf_none
    intro hm
    obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
    have := (hg.fresh p hp).1
    rw [he] at this
    rw [this] at hz
    cases hz
  refine ⟨fun z hz => ?_, fun p hp => ?_, ?_⟩
  · simp only [renameEnv, hnotg z hz, hz, ite_true]
  · simp only [renameEnv, ghostOf_mem hg.snd_nodup hp]
  · apply (Ctx.holds_rename Γ _).2 hρ
    intro y hy
    cases memDec y (A.map Prod.fst) with
    | isTrue hyA =>
      obtain ⟨p, hp, he⟩ := List.mem_map.mp hyA
      obtain ⟨y₀⟩ := p
      simp only at he
      subst he
      rw [gh_of_mem hg.fst_nodup hp]
      simp only [renameEnv, ghostOf_mem hg.snd_nodup hp]
      obtain ⟨i, hi, _⟩ := hg.ref _ hp
      exact (hag _ (by simp [hi])).symm
    | isFalse hyA =>
      rw [gh_of_not_mem hyA]
      have hny : ghostOf A y = none := by
        apply ghostOf_none
        intro hm
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
        exact (hg.fresh p hp).2.1 (he ▸ hy)
      simp only [renameEnv, hny]
      by_cases hs : (Ψ y).isSome = true
      · simp only [hs, ite_true]
        rw [hun y hs hyA, hag y hs]
      · simp only [hs]
        rfl

end Goose.Ref
