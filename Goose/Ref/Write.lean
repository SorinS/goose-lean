import Goose.Ref.Preserve

/-!
# λG with a store: writes

The statements that write storage a variable may already refer to:
`x = a`, `x[i] = a`, `x.push(a)`, `x.pop()`, and the rebinding `x .= y`,
which writes no storage but changes `x`'s view.

The argument is the same each time. The write is at the location `ℓ` that
`x` refers to. A variable in scope whose kind differs from `x`'s, or whose
roots are apart from `x`'s, refers elsewhere (`view_unaffected`): its view
is unchanged. The others are the ones the rule renamed to ghosts, so the
old context, renamed, still holds with each ghost standing for the old
view (`holds_rename`); and what the rule adds about the new views (the
assigned value, `len x = len x₀ + 1`, the bridges) is checked against the
store.
-/

namespace Goose.Ref

open Goose.Core

theorem Ctx.holds_append {ρ : Env} : ∀ (Γ₁ Γ₂ : Ctx), Ctx.holds ρ (Γ₁ ++ Γ₂) ↔ Ctx.holds ρ Γ₁ ∧ Ctx.holds ρ Γ₂
  | [], _ => by simp [Ctx.holds]
  | e :: Γ₁, Γ₂ => by
    simp only [List.cons_append, Ctx.holds]
    rw [Ctx.holds_append Γ₁ Γ₂, and_assoc]

theorem holds_rebinds {ρ : Env} {Ψ : KCtx} :
    ∀ {A : List (Var × Var)}, (∀ p ∈ A, ∃ j, Ψ p.1 = some j ∧ (ρ p.1).hasTy j.kind.base = true) →
      Ctx.holds ρ (rebinds Ψ A)
  | [], _ => trivial
  | p :: A, h => by
    obtain ⟨j, hj, hty⟩ := h p (List.mem_cons_self ..)
    refine ⟨?_, holds_rebinds (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩
    show (RType.plain (kbase Ψ p.1)).denote ρ (ρ p.1)
    refine ⟨?_, trivial⟩
    simp only [RType.plain, kbase, hj, Option.map_some, Option.getD_some]
    exact hty

theorem holds_growBridges {ρ : Env} {A : List (Var × Var)}
    (h : ∀ p ∈ A, (ρ p.2).len ≤ (ρ p.1).len) : Ctx.holds ρ (growBridges A) := by
  induction A with
  | nil => trivial
  | cons p A ih => exact ⟨h p (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem holds_shrinkBridges {ρ : Env} {A : List (Var × Var)}
    (h : ∀ p ∈ A, (ρ p.1).len ≤ (ρ p.2).len) : Ctx.holds ρ (shrinkBridges A) := by
  induction A with
  | nil => trivial
  | cons p A ih => exact ⟨h p (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem gh_mem {A : List (Var × Var)} (hnd : (A.map Prod.fst).Nodup) {x : Var}
    (hx : x ∈ A.map Prod.fst) : ∃ x₀, (x, x₀) ∈ A ∧ gh A x = x₀ := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hx
  obtain ⟨y, y₀⟩ := p
  simp only at he
  subst he
  exact ⟨y₀, hp, gh_of_mem hnd hp⟩

/-- An atom in scope, renamed, reads in the renamed valuation what it read
in the old view. -/
theorem Atom.eval_rename {Ψ : KCtx} {A : List (Var × Var)} {ρn E E' : Env}
    (hnd : (A.map Prod.fst).Nodup)
    (h1 : ∀ z, (Ψ z).isSome = true → ρn z = E' z) (h2 : ∀ p ∈ A, ρn p.2 = E p.1)
    (hun : ∀ z, (Ψ z).isSome = true → z ∉ A.map Prod.fst → E' z = E z) :
    ∀ {a : Atom}, a.inDom Ψ → (a.rename A).eval ρn = a.eval E
  | .var w, hin => by
    simp only [Atom.rename, Atom.eval]
    cases memDec w (A.map Prod.fst) with
    | isTrue hw =>
      obtain ⟨w₀, hm, hg⟩ := gh_mem hnd hw
      rw [hg]; exact h2 _ hm
    | isFalse hw => rw [gh_of_not_mem hw, h1 w hin, hun w hin hw]
  | .int _, _ => rfl
  | .bool _, _ => rfl

/-- Two references of a kind other than `val` at the same location have the
same kind: the location's object says which. -/
theorem KindAt.same_loc {σ : Store} {k k' : Kind} {ℓ : Loc} (h : KindAt σ k (.ref ℓ))
    (h' : KindAt σ k' (.ref ℓ)) : k = k' := by
  cases k with
  | val => obtain ⟨v, hv⟩ := h; cases hv
  | cell B =>
    obtain ⟨l, a, hl, ha⟩ := h
    cases hl
    cases k' with
    | val => obtain ⟨v, hv⟩ := h'; cases hv
    | cell B' => obtain ⟨l', b, hl', hb⟩ := h'; cases hl'; rw [ha] at hb; cases hb; rfl
    | arr => obtain ⟨l', b, hl', hb⟩ := h'; cases hl'; rw [ha] at hb; cases hb
  | arr =>
    obtain ⟨l, a, hl, ha⟩ := h
    cases hl
    cases k' with
    | val => obtain ⟨v, hv⟩ := h'; cases hv
    | cell B' => obtain ⟨l', b, hl', hb⟩ := h'; cases hl'; rw [ha] at hb; cases hb
    | arr => rfl

/-- A variable whose kind differs from `x`'s, or whose roots are apart from
`x`'s, does not refer to `x`'s location: a write there leaves its view. -/
theorem view_unaffected {Ψ : KCtx} {Γ : Ctx} {σ : Store} {T : Frame} (hwf : FrameWF T)
    (henv : EnvOK Ψ Γ σ T) {x : Var} {i : VInfo} {ℓ : Loc} {o' : Obj} (hx : Ψ x = some i)
    (hxℓ : T.ρ x = .ref ℓ) {z : Var} {j : VInfo} (hz : Ψ z = some j)
    (hsep : j.kind ≠ i.kind ∨ rootsApart j.roots i.roots = true) :
    viewEnv (σ.set ℓ o') T.ρ z = viewEnv σ T.ρ z := by
  simp only [viewEnv]
  apply RVal.view_set_other
  intro l hl he
  subst he
  rcases hsep with hk | ha
  · exact hk (KindAt.same_loc (hl ▸ henv.kind z j hz) (hxℓ ▸ henv.kind x i hx))
  · exact loc_ne_of_apart hwf (henv.root z j l hz hl) (henv.root x i l hx hxℓ) ha

/-- A write of mode `m` at `x`'s location, permitted through all of `x`'s
roots: the store stays well formed, the change is within the activation's
permission, and every variable keeps its kind. -/
theorem write_facts {Ψ : KCtx} {Γ : Ctx} {σ : Store} {next : Nat} {T : Frame} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) {x : Var} {i : VInfo} {ℓ : Loc} {o o' : Obj} {m : Mode}
    (hx : Ψ x = some i) (hxℓ : T.ρ x = .ref ℓ) (hσ : σ ℓ = some o)
    (hperm : i.roots.all (Root.permits T.fn.modes T.fn.gmode m) = true) (hrel : Obj.rel m o o')
    (hcell : ∀ B v, o' = .cell B v → v.hasTy B = true) :
    StoreOK (σ.set ℓ o') next ∧ Changed T σ (σ.set ℓ o') ∧
      (∀ z j, Ψ z = some j → KindAt (σ.set ℓ o') j.kind (T.ρ z)) := by
  have hcellsame : ∀ B v, o = .cell B v → ∃ v', o' = .cell B v' := by
    intro B v ho; subst ho
    cases m <;> simp only [Obj.rel] at hrel
    · exact ⟨v, hrel⟩
    · exact ⟨v, hrel⟩
    · exact hrel
  have harrsame : ∀ xs, o = .arr xs → ∃ ys, o' = .arr ys := by
    intro xs ho; subst ho
    cases m <;> simp only [Obj.rel] at hrel
    · exact ⟨xs, hrel⟩
    · obtain ⟨ys, h, _⟩ := hrel; exact ⟨ys, h⟩
    · exact hrel
  refine ⟨⟨fun l B v hl => ?_, fun m' s hm => ?_, fun g => ?_⟩, fun l o₀ hl => ?_,
    fun z j hz => KindAt.set hσ hcellsame harrsame (henv.kind z j hz)⟩
  · by_cases hlℓ : l = ℓ
    · subst hlℓ; simp only [Store.set_same, Option.some.injEq] at hl; exact hcell B v hl
    · rw [Store.set_other _ _ hlℓ] at hl; exact hpre.store.cells l B v hl
  · have : (Goose.Noalias.Loc.act m' s : Loc) ≠ ℓ := by
      intro he; rw [← he, hpre.store.fresh m' s hm] at hσ; cases hσ
    rw [Store.set_other _ _ this]; exact hpre.store.fresh m' s hm
  · obtain ⟨xs, hxs⟩ := hpre.store.globs g
    by_cases hg : (Goose.Noalias.Loc.glob g : Loc) = ℓ
    · rw [← hg] at hσ ⊢; rw [hxs] at hσ; cases hσ
      obtain ⟨ys, hys⟩ := harrsame xs rfl
      exact ⟨ys, by rw [Store.set_same, hys]⟩
    · exact ⟨xs, by rw [Store.set_other _ _ hg]; exact hxs⟩
  · by_cases hlℓ : l = ℓ
    · subst hlℓ
      rw [hσ] at hl; cases hl
      refine ⟨o', Store.set_same _ _ _, fun _ => Obj.rel_mono ?_ hrel⟩
      obtain ⟨r, hr, hat⟩ := henv.root x i l hx hxℓ
      exact permits_le_permOf hpre.wf.plen hat (List.all_eq_true.mp hperm r hr)
    · exact ⟨o₀, by rw [Store.set_other _ _ hlℓ, hl], fun _ => Obj.rel_refl _ _⟩

/-- The uncovered variables keep their views. -/
theorem unaffected_of_covers {Ψ : KCtx} {Γ : Ctx} {σ : Store} {T : Frame} (hwf : FrameWF T)
    (henv : EnvOK Ψ Γ σ T) {x : Var} {i : VInfo} {ℓ : Loc} {o' : Obj} (hx : Ψ x = some i)
    (hxℓ : T.ρ x = .ref ℓ) {A : List (Var × Var)}
    (hcov : Covers Ψ A (fun j => j.kind = i.kind ∧ rootsApart j.roots i.roots = false)) :
    ∀ z, (Ψ z).isSome = true → z ∉ A.map Prod.fst → viewEnv (σ.set ℓ o') T.ρ z = viewEnv σ T.ρ z := by
  intro z hz hzA
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hz
  apply view_unaffected hwf henv hx hxℓ hj
  by_cases hk : j.kind = i.kind
  · right
    cases ha : rootsApart j.roots i.roots with
    | true => rfl
    | false => exact absurd (hcov z j hj ⟨hk, ha⟩) hzA
  · left; exact hk

/-- The facts every renaming write leaves: the renamed valuation, agreeing
with the new view in scope, giving each ghost its old view, satisfying the
renamed context and the rebinds. -/
theorem rename_facts {Ψ : KCtx} {Γ : Ctx} {σ σ' : Store} {T : Frame} (hcells : CellsOK σ')
    (henv : EnvOK Ψ Γ σ T) {A : List (Var × Var)} (hg : GhostsOK Ψ Γ T.fn.pnames A)
    (hkind : ∀ z j, Ψ z = some j → KindAt σ' j.kind (T.ρ z))
    (hun : ∀ z, (Ψ z).isSome = true → z ∉ A.map Prod.fst → viewEnv σ' T.ρ z = viewEnv σ T.ρ z) :
    ∃ ρn : Env, (∀ z, (Ψ z).isSome = true → ρn z = viewEnv σ' T.ρ z) ∧
      (∀ p ∈ A, ρn p.2 = viewEnv σ T.ρ p.1) ∧
      Ctx.holds ρn (rebinds Ψ A) ∧ Ctx.holds ρn (Ctx.rename A Γ) ∧
      (∀ {a : Atom}, a.inDom Ψ → (a.rename A).eval ρn = a.eval (viewEnv σ T.ρ)) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  obtain ⟨h1, h2, h3⟩ := holds_rename hag hρw hg hun
  refine ⟨_, h1, h2, holds_rebinds (fun p hp => ?_), h3,
    fun hin => Atom.eval_rename hg.fst_nodup h1 h2 hun hin⟩
  obtain ⟨j, hj, hk⟩ := hg.ref p hp
  refine ⟨j, hj, ?_⟩
  rw [h1 p.1 (by simp [hj])]
  exact KindAt.hasTy hcells hk (hkind p.1 j hj)

/-! ## Free variables after renaming -/

theorem Ctx.fv_append : ∀ (Γ₁ Γ₂ : Ctx), Ctx.fv (Γ₁ ++ Γ₂) = Ctx.fv Γ₁ ++ Ctx.fv Γ₂
  | [], _ => rfl
  | e :: Γ₁, Γ₂ => by simp only [List.cons_append, Ctx.fv, Ctx.fv_append Γ₁ Γ₂, List.append_assoc]

theorem notin_fv_rename {A : List (Var × Var)} {Γ : Ctx} {y : Var} (hy : y ∉ Ctx.fv Γ)
    (hyA : y ∉ A.map Prod.snd) : y ∉ Ctx.fv (Ctx.rename A Γ) := by
  intro h
  obtain ⟨w, hw, he⟩ := Ctx.fv_rename_sub h
  rcases lookupD_mem w A w with hd | hm
  · have : gh A w = w := hd
    rw [this] at he; subst he; exact hy hw
  · apply hyA
    rw [← he]
    exact List.mem_map_of_mem (f := Prod.snd) hm

theorem notin_fv_rebinds {Ψ : KCtx} {A : List (Var × Var)} {y : Var} (hy : y ∉ A.map Prod.fst) :
    y ∉ Ctx.fv (rebinds Ψ A) := by
  induction A with
  | nil => simp [rebinds, Ctx.fv]
  | cons p A ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hy
    simp only [rebinds, List.map_cons, Ctx.fv, Entry.fv, RType.fv, RType.plain, Pred.fv,
      List.mem_append, List.mem_cons, not_or]
    exact ⟨⟨hy.1, by simp⟩, ih hy.2⟩

theorem notin_fv_growBridges {A : List (Var × Var)} {y : Var} (hy : y ∉ A.map Prod.fst)
    (hy' : y ∉ A.map Prod.snd) : y ∉ Ctx.fv (growBridges A) := by
  induction A with
  | nil => simp [growBridges, Ctx.fv]
  | cons p A ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hy hy'
    simp only [growBridges, List.map_cons, Ctx.fv, Entry.fv, Pred.fv, ITerm.fv, List.mem_append,
      List.mem_cons, not_or]
    exact ⟨⟨by simp [hy'.1], by simp [hy.1]⟩, ih hy.2 hy'.2⟩

theorem notin_fv_shrinkBridges {A : List (Var × Var)} {y : Var} (hy : y ∉ A.map Prod.fst)
    (hy' : y ∉ A.map Prod.snd) : y ∉ Ctx.fv (shrinkBridges A) := by
  induction A with
  | nil => simp [shrinkBridges, Ctx.fv]
  | cons p A ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hy hy'
    simp only [shrinkBridges, List.map_cons, Ctx.fv, Entry.fv, Pred.fv, ITerm.fv, List.mem_append,
      List.mem_cons, not_or]
    exact ⟨⟨by simp [hy.1], by simp [hy'.1]⟩, ih hy.2 hy'.2⟩

theorem notin_A_of_none {Ψ : KCtx} {Γ : Ctx} {pn : List Var} {A : List (Var × Var)}
    (hg : GhostsOK Ψ Γ pn A) {y : Var} (hy : Ψ y = none) : y ∉ A.map Prod.fst := by
  intro h
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  obtain ⟨j, hj, _⟩ := hg.ref p hp
  rw [he, hy] at hj; cases hj

/-! ## The writing statements -/

variable {Δ₀ : Sigs} {P : Prog} {pe : PureEnv} {σ : Store} {next : Nat} {T : Frame}
  {kc : List Stmt} {rest : List Frame}

theorem step_rebind {Ψ : KCtx} {Γ : Ctx} {x y x₀ : Var} {kd : Kind} {R R' : List Root} {rb' : Bool}
    (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T) (hx : Ψ x = some ⟨kd, R, true⟩)
    (hy : Ψ y = some ⟨kd, R', rb'⟩) (hk : kd ≠ .val) (hxp : x ∉ T.fn.pnames)
    (hg : GhostsOK Ψ Γ T.fn.pnames [(x, x₀)]) :
    StepRes Δ₀ P σ next T kc rest (Ψ.set x ⟨kd, R', true⟩)
      (.bind x (selfTy kd.base ((Atom.var y).rename [(x, x₀)])) :: Ctx.rename [(x, x₀)] Γ)
      (stepStmt P pe true σ next T (.rebind x y) kc rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  have hkx := henv.kind x _ hx
  have hky := henv.kind y _ hy
  obtain ⟨ℓx, _, hρx, _⟩ := kind_ref hk hkx
  obtain ⟨ℓ, _, hρy, _⟩ := kind_ref hk hky
  simp only [stepStmt, hρx, hρy]
  have hun : ∀ z, (Ψ z).isSome = true → z ∉ [(x, x₀)].map Prod.fst →
      viewEnv σ (T.ρ.set x (.ref ℓ)) z = viewEnv σ T.ρ z := by
    intro z _ hz
    have : z ≠ x := by simpa using hz
    simp [viewEnv, REnv.set, this]
  obtain ⟨h1, h2, h3⟩ := holds_rename hag hρw hg hun
  refine .plain (pre := []) hpre.store (Changed.refl T σ)
    (fun p hp => REnv.set_other _ _ (fun he => hxp (he ▸ hp))) ?_ (.nil (CtxLE.refl _ _))
  refine ⟨fun z j hz => ?_, fun z j l hz hzl => ?_, renameEnv [(x, x₀)] Ψ ρw (viewEnv σ T.ρ)
    (viewEnv σ (T.ρ.set x (.ref ℓ))), fun z hz => ?_, ?_, h3⟩
  · by_cases hzx : z = x
    · subst hzx
      simp only [KCtx.set_same, Option.some.injEq] at hz; subst hz
      show KindAt σ kd (T.ρ.set z (.ref ℓ) z)
      rw [REnv.set_same, ← hρy]; exact hky
    · rw [KCtx.set_other _ _ hzx] at hz
      show KindAt σ j.kind (T.ρ.set x (.ref ℓ) z)
      rw [REnv.set_other _ _ hzx]; exact henv.kind z j hz
  · by_cases hzx : z = x
    · subst hzx
      simp only [KCtx.set_same, Option.some.injEq] at hz; subst hz
      have : l = ℓ := by
        have h' : T.ρ.set z (.ref ℓ) z = .ref l := hzl
        rw [REnv.set_same] at h'; cases h'; rfl
      subst this
      exact henv.root y ⟨kd, R', rb'⟩ l hy hρy
    · rw [KCtx.set_other _ _ hzx] at hz
      have h' : T.ρ.set x (.ref ℓ) z = .ref l := hzl
      rw [REnv.set_other _ _ hzx] at h'
      exact henv.root z j l hz h'
  · by_cases hzx : z = x
    · subst hzx; exact h1 z (by simp [hx])
    · rw [KCtx.set_other _ _ hzx] at hz; exact h1 z hz
  · show (selfTy kd.base ((Atom.var y).rename [(x, x₀)])).denote _ (renameEnv [(x, x₀)] Ψ ρw _ _ x)
    rw [h1 x (by simp [hx])]
    have hev := Atom.eval_rename (a := .var y) hg.fst_nodup h1 h2 hun (by simp [Atom.inDom, hy])
    have hxv : viewEnv σ (T.ρ.set x (.ref ℓ)) x = (Atom.var y).eval (viewEnv σ T.ρ) := by
      simp [viewEnv, Atom.eval, hρy]
    rw [hxv, ← hev]
    apply selfTy_sound
    rw [hev]
    simpa [Atom.eval, viewEnv] using KindAt.hasTy hpre.store.cells hk hky

theorem step_assign {Ψ : KCtx} {Γ : Ctx} {x : Var} {a : Atom} {B : BaseTy} {R : List Root} {rb : Bool}
    {A : List (Var × Var)} (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T)
    (hx : Ψ x = some ⟨.cell B, R, rb⟩) (hperm : R.all (Root.permits T.fn.modes T.fn.gmode .any) = true)
    (ha : AtomTy Γ a B) (hin : a.inDom Ψ)
    (hcov : Covers Ψ A (fun i => i.kind = .cell B ∧ rootsApart i.roots R = false))
    (hg : GhostsOK Ψ Γ T.fn.pnames A) :
    StepRes Δ₀ P σ next T kc rest Ψ (.bind x (selfTy B (a.rename A)) :: rebinds Ψ A ++ Ctx.rename A Γ)
      (stepStmt P pe true σ next T (.assign x a) kc rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  obtain ⟨ℓ, v₀, hxℓ, hσ⟩ := henv.kind x _ hx
  have hav : a.eval ρw = a.eval (viewEnv σ T.ρ) := Atom.eval_scope hag hin
  have hty : (a.eval (viewEnv σ T.ρ)).hasTy B = true := hav ▸ ha.sound hρw
  simp only [stepStmt, hxℓ, hσ, hty, ite_true]
  obtain ⟨hst, hch, hkind⟩ := write_facts (o' := .cell B (a.eval (viewEnv σ T.ρ))) (m := .any)
    hpre henv hx hxℓ hσ hperm ⟨_, rfl⟩ (fun B' v h => by cases h; exact hty)
  have hun := unaffected_of_covers (o' := .cell B (a.eval (viewEnv σ T.ρ))) hpre.wf henv hx hxℓ hcov
  obtain ⟨ρn, h1, _, hreb, hren, hev⟩ := rename_facts hst.cells henv hg hkind hun
  refine .plain (pre := []) hst hch (fun _ _ => rfl) ⟨hkind, henv.root, ρn, h1, ?_⟩
    (.nil (CtxLE.refl _ _))
  refine (Ctx.holds_append _ _).2 ⟨⟨?_, hreb⟩, hren⟩
  show (selfTy B (a.rename A)).denote ρn (ρn x)
  rw [h1 x (by simp [hx])]
  have hxv : viewEnv (σ.set ℓ (.cell B (a.eval (viewEnv σ T.ρ)))) T.ρ x = a.eval (viewEnv σ T.ρ) := by
    simp [viewEnv, hxℓ, RVal.view, Obj.view]
  rw [hxv, ← hev hin]
  exact selfTy_sound (by rw [hev hin]; exact hty)

/-- An element write changes no view a refinement can see. -/
theorem view_same_store {σ : Store} {ρ : REnv} {ℓ : Loc} {xs ys : List Int} (hσ : σ ℓ = some (.arr xs))
    (hlen : ys.length = xs.length) (z : Var) :
    (viewEnv σ ρ z).Same (viewEnv (σ.set ℓ (.arr ys)) ρ z) := by
  simp only [viewEnv]
  cases ρ z with
  | val v => exact Val.Same.refl _
  | ref l =>
    by_cases hl : l = ℓ
    · subst hl
      simp only [RVal.view, hσ, Store.set_same, Obj.view]
      exact ⟨rfl, rfl, by simp [Val.len, hlen], fun B => by cases B <;> rfl⟩
    · rw [RVal.view_set_other (.ref l) (fun l' h => by cases h; exact hl)]
      exact Val.Same.refl _

theorem step_store {Ψ : KCtx} {Γ : Ctx} {x : Var} {i a : Atom} {R : List Root} {rb : Bool} {Bi : BaseTy}
    (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T) (hx : Ψ x = some ⟨.arr, R, rb⟩)
    (hperm : R.all (Root.permits T.fn.modes T.fn.gmode .grow) = true)
    (hi : AtomTy Γ i Bi) (hBi : Bi.isNum = true) (hiin : i.inDom Ψ) (ha : AtomTy Γ a .int)
    (hain : a.inDom Ψ) (hb : Valid Γ (inBounds (.var x) i)) :
    StepRes Δ₀ P σ next T kc rest Ψ Γ (stepStmt P pe true σ next T (.store x i a) kc rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  obtain ⟨ℓ, xs, hxℓ, hσ⟩ := henv.kind x _ hx
  obtain ⟨n, hn⟩ := Val.hasTy_num hBi (hi.sound hρw)
  obtain ⟨m, hm⟩ := Val.hasTy_int.1 (ha.sound hρw)
  have hb' : 0 ≤ (i.eval ρw).toInt ∧ (i.eval ρw).toInt < (ρw x).len := by
    have := hb ρw hρw
    simp only [inBounds, Pred.denote, ITerm.denote, Atom.term_denote, Atom.lenTerm_denote] at this
    exact this
  rw [hn, hag x (by simp [hx])] at hb'
  simp only [viewEnv, hxℓ, RVal.view, hσ, Obj.view, Val.len_slice, Val.toInt_int] at hb'
  rw [Atom.eval_scope hag hiin] at hn
  rw [Atom.eval_scope hag hain] at hm
  have hbound : 0 ≤ n ∧ n < (xs.length : Int) := ⟨hb'.1, hb'.2⟩
  simp only [stepStmt, hxℓ, hσ, hn, hm, hbound, and_self, ite_true]
  obtain ⟨hst, hch, hkind⟩ := write_facts (o' := .arr (xs.set n.toNat m)) (m := .grow)
    hpre henv hx hxℓ hσ hperm ⟨_, rfl, by simp⟩ (fun _ _ h => by cases h)
  refine .plain (pre := []) hst hch (fun _ _ => rfl) ⟨hkind, henv.root, ?_⟩ (.nil (CtxLE.refl _ _))
  refine ⟨fun z => if (Ψ z).isSome then viewEnv (σ.set ℓ (.arr (xs.set n.toNat m))) T.ρ z else ρw z,
    fun z hz => by simp [hz], Ctx.holds_same (fun z => ?_) Γ hρw⟩
  by_cases hz : (Ψ z).isSome = true
  · simp only [hz, ite_true]
    rw [hag z hz]
    exact view_same_store hσ (by simp) z
  · simp only [hz]
    exact Val.Same.refl _

theorem step_push {Ψ : KCtx} {Γ : Ctx} {x : Var} {a : Atom} {R : List Root} {rb : Bool}
    {A : List (Var × Var)} (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T)
    (hx : Ψ x = some ⟨.arr, R, rb⟩) (hperm : R.all (Root.permits T.fn.modes T.fn.gmode .grow) = true)
    (ha : AtomTy Γ a .int) (hin : a.inDom Ψ) (hxA : x ∈ A.map Prod.fst)
    (hcov : Covers Ψ A (fun i => i.kind = .arr ∧ rootsApart i.roots R = false))
    (hg : GhostsOK Ψ Γ T.fn.pnames A) :
    StepRes Δ₀ P σ next T kc rest Ψ
      (.cond (.eq (.len x) (.add (.len (gh A x)) (.const 1))) :: growBridges A ++ rebinds Ψ A ++
        Ctx.rename A Γ)
      (stepStmt P pe true σ next T (.push x a) kc rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  obtain ⟨ℓ, xs, hxℓ, hσ⟩ := henv.kind x _ hx
  obtain ⟨m, hm⟩ := Val.hasTy_int.1 (ha.sound hρw)
  rw [Atom.eval_scope hag hin] at hm
  simp only [stepStmt, hxℓ, hσ, hm]
  obtain ⟨hst, hch, hkind⟩ := write_facts (o' := .arr (xs ++ [m])) (m := .grow)
    hpre henv hx hxℓ hσ hperm ⟨_, rfl, by simp⟩ (fun _ _ h => by cases h)
  have hun := unaffected_of_covers (o' := .arr (xs ++ [m])) hpre.wf henv hx hxℓ hcov
  obtain ⟨ρn, h1, h2, hreb, hren, _⟩ := rename_facts hst.cells henv hg hkind hun
  have hgrow : ∀ z, (viewEnv σ T.ρ z).len ≤ (viewEnv (σ.set ℓ (.arr (xs ++ [m]))) T.ρ z).len := by
    intro z
    simp only [viewEnv]
    cases T.ρ z with
    | val _ => exact Int.le_refl _
    | ref l =>
      by_cases hl : l = ℓ
      · subst hl; simp [RVal.view, hσ, Obj.view, Val.len]; omega
      · rw [RVal.view_set_other (.ref l) (fun l' h => by cases h; exact hl)]; exact Int.le_refl _
  refine .plain (pre := []) hst hch (fun _ _ => rfl) ⟨hkind, henv.root, ρn, h1, ?_⟩
    (.nil (CtxLE.refl _ _))
  refine (Ctx.holds_append _ _).2 ⟨(Ctx.holds_append _ _).2 ⟨⟨?_, holds_growBridges ?_⟩, hreb⟩, hren⟩
  · obtain ⟨x₀, hm₀, hgx⟩ := gh_mem hg.fst_nodup hxA
    show (ρn x).len = (ρn (gh A x)).len + 1
    rw [hgx, h2 _ hm₀, h1 x (by simp [hx])]
    simp [viewEnv, hxℓ, RVal.view, hσ, Obj.view, Val.len]
  · intro p hp
    obtain ⟨j, hj, _⟩ := hg.ref p hp
    rw [h2 p hp, h1 p.1 (by simp [hj])]
    exact hgrow p.1

theorem step_pop {Ψ : KCtx} {Γ : Ctx} {y x : Var} {R : List Root} {rb : Bool}
    {A : List (Var × Var)} (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T)
    (hx : Ψ x = some ⟨.arr, R, rb⟩) (hperm : R.all (Root.permits T.fn.modes T.fn.gmode .any) = true)
    (hne : Valid Γ (.lt (.const 0) (.len x))) (hy : Fresh Ψ Γ T.fn y) (hyA : y ∉ A.map Prod.snd)
    (hxA : x ∈ A.map Prod.fst)
    (hcov : Covers Ψ A (fun i => i.kind = .arr ∧ rootsApart i.roots R = false))
    (hg : GhostsOK Ψ Γ T.fn.pnames A) :
    StepRes Δ₀ P σ next T kc rest (Ψ.set y .plain)
      (.bind y (.plain .int) :: .cond (.eq (.add (.len x) (.const 1)) (.len (gh A x))) ::
        shrinkBridges A ++ rebinds Ψ A ++ Ctx.rename A Γ)
      (stepStmt P pe true σ next T (.pop y x) kc rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  obtain ⟨ℓ, xs, hxℓ, hσ⟩ := henv.kind x _ hx
  have hne' := hne ρw hρw
  simp only [Pred.denote, ITerm.denote] at hne'
  rw [hag x (by simp [hx])] at hne'
  simp only [viewEnv, hxℓ, RVal.view, hσ, Obj.view, Val.len_slice] at hne'
  obtain ⟨m, hlast⟩ : ∃ m, xs.getLast? = some m := by
    cases h : xs.getLast? with
    | some m => exact ⟨m, rfl⟩
    | none =>
      rw [List.getLast?_eq_none_iff] at h
      subst h; simp at hne'
  simp only [stepStmt, hxℓ, hσ, hlast]
  obtain ⟨hst, hch, hkind⟩ := write_facts (o' := .arr xs.dropLast) (m := .any)
    hpre henv hx hxℓ hσ hperm ⟨_, rfl⟩ (fun _ _ h => by cases h)
  have hun := unaffected_of_covers (o' := .arr xs.dropLast) hpre.wf henv hx hxℓ hcov
  obtain ⟨ρn, h1, h2, hreb, hren, _⟩ := rename_facts hst.cells henv hg hkind hun
  have hshrink : ∀ z, (viewEnv (σ.set ℓ (.arr xs.dropLast)) T.ρ z).len ≤ (viewEnv σ T.ρ z).len := by
    intro z
    simp only [viewEnv]
    cases T.ρ z with
    | val _ => exact Int.le_refl _
    | ref l =>
      by_cases hl : l = ℓ
      · subst hl; simp [RVal.view, hσ, Obj.view, Val.len]
      · rw [RVal.view_set_other (.ref l) (fun l' h => by cases h; exact hl)]; exact Int.le_refl _
  have hyF := notin_A_of_none hg hy.1
  obtain ⟨x₀, hm₀, hgx⟩ := gh_mem hg.fst_nodup hxA
  have hyfv : y ∉ Ctx.fv ((.cond (.eq (.add (.len x) (.const 1)) (.len (gh A x))) ::
      shrinkBridges A) ++ rebinds Ψ A ++ Ctx.rename A Γ) := by
    have hyx : y ≠ x := fun he => by subst he; rw [hy.1] at hx; cases hx
    have hyx₀ : y ≠ x₀ := fun he => hyA (he ▸ List.mem_map_of_mem (f := Prod.snd) hm₀)
    simp only [Ctx.fv_append, List.mem_append, not_or]
    refine ⟨⟨?_, notin_fv_rebinds hyF⟩, notin_fv_rename hy.2.1 hyA⟩
    simp only [Ctx.fv, List.mem_append, not_or]
    refine ⟨?_, notin_fv_shrinkBridges hyF hyA⟩
    simp [Entry.fv, Pred.fv, ITerm.fv, hgx, hyx, hyx₀]
  have hholds : Ctx.holds ρn ((.cond (.eq (.add (.len x) (.const 1)) (.len (gh A x))) ::
      shrinkBridges A) ++ rebinds Ψ A ++ Ctx.rename A Γ) := by
    refine (Ctx.holds_append _ _).2 ⟨(Ctx.holds_append _ _).2 ⟨⟨?_, holds_shrinkBridges ?_⟩, hreb⟩, hren⟩
    · show (ρn x).len + 1 = (ρn (gh A x)).len
      rw [hgx, h2 _ hm₀, h1 x (by simp [hx])]
      have hlen := List.length_dropLast (xs := xs)
      simp [viewEnv, hxℓ, RVal.view, hσ, Obj.view, Val.len, hlen]
      omega
    · intro p hp
      obtain ⟨j, hj, _⟩ := hg.ref p hp
      rw [h2 p hp, h1 p.1 (by simp [hj])]
      exact hshrink p.1
  refine .plain (pre := []) hst hch (fun p hp => REnv.set_other _ _ (fun he => hy.2.2 (he ▸ hp)))
    ?_ (.nil (CtxLE.refl _ _))
  exact EnvOK.bind (⟨hkind, henv.root, ρn, h1, hholds⟩ : EnvOK _ _ _ T) h1 hholds hy.1 hyfv
    (r := .val (.int m)) (i := .plain) ⟨_, rfl⟩ (fun _ h => by cases h)
    (⟨rfl, trivial⟩ : (RType.plain .int).denote _ _) kc

end Goose.Ref
