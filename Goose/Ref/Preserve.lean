import Goose.Ref.State

/-!
# λG with a store: one statement

For each typing rule, what one step of its statement gives
(`stmt_step`): the step does not go wrong; it aborts (at a cast in a λG
expression), or it reaches a state that satisfies a context from which
the rest of the statement (nothing, or the statements it unfolds to) is
typed to the rule's result, having changed the store only within the
activation's permissions; or, for a call, it begins a callee that is well
typed and whose every possible return resumes the caller in the rule's
result.
-/

namespace Goose.Ref

open Goose.Core

/-! ## Sequences and consequence -/

/-- A list of statements typed in sequence. -/
inductive SeqTy (Δ₀ : Sigs) (P : Prog) (fr : FnDef) : KCtx → Ctx → List Stmt → KCtx → Ctx → Prop where
  | nil {Ψ Γ Ψ' Γ'} : CtxLE Ψ Γ Ψ' Γ' → SeqTy Δ₀ P fr Ψ Γ [] Ψ' Γ'
  | cons {Ψ Γ s Ψ₁ Γ₁ ss Ψ' Γ'} :
      STy Δ₀ P fr Ψ Γ s Ψ₁ Γ₁ → SeqTy Δ₀ P fr Ψ₁ Γ₁ ss Ψ' Γ' → SeqTy Δ₀ P fr Ψ Γ (s :: ss) Ψ' Γ'

theorem SeqTy.weaken {Δ₀ : Sigs} {P : Prog} {fr : FnDef} {Ψ'' : KCtx} {Γ'' : Ctx} :
    ∀ {Ψ Γ ss Ψ' Γ'}, SeqTy Δ₀ P fr Ψ Γ ss Ψ' Γ' → CtxLE Ψ' Γ' Ψ'' Γ'' → SeqTy Δ₀ P fr Ψ Γ ss Ψ'' Γ''
  | _, _, _, _, _, .nil h, hle => .nil (h.trans hle)
  | _, _, _, _, _, .cons h hs, hle => .cons h (hs.weaken hle)

theorem SeqTy.one {Δ₀ : Sigs} {P : Prog} {fr : FnDef} {Ψ Γ s Ψ' Γ'}
    (h : STy Δ₀ P fr Ψ Γ s Ψ' Γ') : SeqTy Δ₀ P fr Ψ Γ [s] Ψ' Γ' :=
  .cons h (.nil (CtxLE.refl _ _))

theorem Atom.eval_scope {Ψ : KCtx} {ρ E : Env} (hag : ∀ z, (Ψ z).isSome = true → ρ z = E z) :
    ∀ {a : Atom}, a.inDom Ψ → a.eval ρ = a.eval E
  | .var x, h => hag x h
  | .int _, _ => rfl
  | .bool _, _ => rfl

theorem RetOK.of_le {d : FnDef} {Ψ Ψ' : KCtx} {Γ Γ' : Ctx} (hle : CtxLE Ψ Γ Ψ' Γ')
    (h : RetOK d Ψ' Γ') : RetOK d Ψ Γ := by
  obtain ⟨hp, hf, hres, hsem⟩ := h
  have dom : ∀ z, (Ψ' z).isSome = true → (Ψ z).isSome = true := by
    intro z hz
    obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hz
    obtain ⟨i, hi, _⟩ := hle.dom z i' hi'
    simp [hi]
  refine ⟨fun p hpm => dom p (hp p hpm), fun z hz => dom z (hf z hz), ?_, fun ρ hρ => ?_⟩
  · cases hr : d.res with
    | var x => rw [hr] at hres; exact dom x hres
    | int _ => trivial
    | bool _ => trivial
  · obtain ⟨ρ', hag, hρ'⟩ := hle.ent ρ hρ
    have h1 := hsem ρ' hρ'
    rw [Atom.eval_scope hag hres] at h1
    exact (RType.denote_congr d.ret (fun y hy => hag y (hf y hy))).1 h1

theorem CodeOK.of_le {Δ₀ : Sigs} {P : Prog} {fr : FnDef} {Ψ Ψ' : KCtx} {Γ Γ' : Ctx} {k : List Stmt}
    (hle : CtxLE Ψ Γ Ψ' Γ') : CodeOK Δ₀ P fr Ψ' Γ' k → CodeOK Δ₀ P fr Ψ Γ k
  | .nil h => .nil (RetOK.of_le hle h)
  | .cons h hk => .cons (.conseq hle h (CtxLE.refl _ _)) hk

theorem CodeOK.append {Δ₀ : Sigs} {P : Prog} {fr : FnDef} {k : List Stmt} :
    ∀ {Ψ Γ pre Ψ' Γ'}, SeqTy Δ₀ P fr Ψ Γ pre Ψ' Γ' → CodeOK Δ₀ P fr Ψ' Γ' k →
      CodeOK Δ₀ P fr Ψ Γ (pre ++ k)
  | _, _, _, _, _, .nil hle, hk => hk.of_le hle
  | _, _, _, _, _, .cons h hs, hk => .cons h (CodeOK.append hs hk)

theorem EnvOK.of_le {Ψ Ψ' : KCtx} {Γ Γ' : Ctx} {σ : Store} {F : Frame} (hle : CtxLE Ψ Γ Ψ' Γ')
    (h : EnvOK Ψ Γ σ F) : EnvOK Ψ' Γ' σ F := by
  refine ⟨fun z i' hi' => ?_, fun z i' ℓ hi' hz => ?_, Holds.of_le hle h.holds⟩
  · obtain ⟨i, hi, hk, _⟩ := hle.dom z i' hi'
    rw [← hk]; exact h.kind z i hi
  · obtain ⟨i, hi, _, _, hr⟩ := hle.dom z i' hi'
    obtain ⟨r, hr', hat⟩ := h.root z i ℓ hi hz
    exact ⟨r, hr r hr', hat⟩

/-- `EnvOK` reads an activation's variables, number and parameters only. -/
theorem EnvOK.frame {Ψ : KCtx} {Γ : Ctx} {σ : Store} {F F' : Frame} (h : EnvOK Ψ Γ σ F)
    (hρ : F'.ρ = F.ρ) (hact : F'.act = F.act) (hpv : F'.pvals = F.pvals) : EnvOK Ψ Γ σ F' := by
  obtain ⟨hk, hr, hh⟩ := h
  refine ⟨fun z i hz => hρ ▸ hk z i hz, fun z i ℓ hz hzl => ?_, hρ ▸ hh⟩
  obtain ⟨r, hrm, hat⟩ := hr z i ℓ hz (hρ ▸ hzl)
  refine ⟨r, hrm, ?_⟩
  cases r <;> simp only [RootAt] at hat ⊢ <;> first | rw [hact]; exact hat | rw [hpv]; exact hat | exact hat

/-! ## What one step gives -/

/-- The innermost activation's step changed the store only as it may: its
own slots in any way, everything else within its permission. -/
def Changed (T : Frame) (σ σ' : Store) : Prop :=
  ∀ ℓ o, σ ℓ = some o → ∃ o', σ' ℓ = some o' ∧ ((∀ s, ℓ ≠ .act T.act s) → Obj.rel (T.permOf ℓ) o o')

theorem Changed.refl (T : Frame) (σ : Store) : Changed T σ σ :=
  fun _ o h => ⟨o, h, fun _ => Obj.rel_refl _ _⟩

/-- What the step of a statement typed `Ψ, Γ ⊢ s ⊣ Ψ', Γ'` gives. -/
inductive StepRes (Δ₀ : Sigs) (P : Prog) (σ : Store) (next : Nat) (T : Frame) (k : List Stmt)
    (rest : List Frame) (Ψ' : KCtx) (Γ' : Ctx) : Outcome → Prop where
  | abort : StepRes Δ₀ P σ next T k rest Ψ' Γ' .abort
  | plain {σ' : Store} {ρ' : REnv} {pre : List Stmt} {Ψ₁ : KCtx} {Γ₁ : Ctx} :
      StoreOK σ' next → Changed T σ σ' → (∀ p ∈ T.fn.pnames, ρ' p = T.ρ p) →
      EnvOK Ψ₁ Γ₁ σ' { T with ρ := ρ', code := pre ++ k } →
      SeqTy Δ₀ P T.fn Ψ₁ Γ₁ pre Ψ' Γ' →
      StepRes Δ₀ P σ next T k rest Ψ' Γ' (.next ⟨σ', next, { T with ρ := ρ', code := pre ++ k } :: rest⟩)
  | call {C : Frame} :
      TopOK Δ₀ P σ C → C.act = next → C.entry = σ →
      (∀ ℓ, (σ ℓ).isSome = true → (C.permOf ℓ).le (T.permOf ℓ) = true) →
      C.dest ∉ T.fn.pnames →
      (∀ σ', Allowed C σ' → CellsOK σ' → ∀ v, C.fn.ret.denote (paramEnv σ' C.fn C.pvals) v →
        EnvOK Ψ' Γ' σ' { T with ρ := T.ρ.set C.dest (.val v), code := k }) →
      (Goose.Noalias.Reach T.nf → Goose.Noalias.Reach C.nf) →
      StepRes Δ₀ P σ next T k rest Ψ' Γ' (.next ⟨σ, next + 1, C :: { T with code := k } :: rest⟩)

theorem StepRes.weaken {Δ₀ : Sigs} {P : Prog} {σ : Store} {next : Nat} {T : Frame} {k : List Stmt}
    {rest : List Frame} {Ψ' Ψ'' : KCtx} {Γ' Γ'' : Ctx} {o : Outcome} (hle : CtxLE Ψ' Γ' Ψ'' Γ'') :
    StepRes Δ₀ P σ next T k rest Ψ' Γ' o → StepRes Δ₀ P σ next T k rest Ψ'' Γ'' o
  | .abort => .abort
  | .plain h1 h2 h3 h4 h5 => .plain h1 h2 h3 h4 (h5.weaken hle)
  | .call h1 h2 h3 h4 h5 h6 h7 =>
    .call h1 h2 h3 h4 h5 (fun σ' ha hc v hv => (h6 σ' ha hc v hv).of_le hle) h7

/-- What every case may assume of the state. -/
structure Pre (σ : Store) (next : Nat) (T : Frame) : Prop where
  store : StoreOK σ next
  wf : FrameWF T
  act : T.act < next

/-! ## Statements that do not touch the store -/

/-- A step that only changes the code. -/
theorem StepRes.code {Δ₀ : Sigs} {P : Prog} {σ : Store} {next : Nat} {T : Frame} {k : List Stmt}
    {rest : List Frame} {Ψ Ψ' : KCtx} {Γ Γ' : Ctx} {pre : List Stmt} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hs : SeqTy Δ₀ P T.fn Ψ Γ pre Ψ' Γ') :
    StepRes Δ₀ P σ next T k rest Ψ' Γ' (.next ⟨σ, next, { T with ρ := T.ρ, code := pre ++ k } :: rest⟩) :=
  .plain hpre.store (Changed.refl T σ) (fun _ _ => rfl) (henv.frame rfl rfl rfl) hs

/-- A new context for the same state, given a witness for it. -/
theorem EnvOK.with_holds {Ψ : KCtx} {Γ Γ' : Ctx} {σ : Store} {T : Frame} (henv : EnvOK Ψ Γ σ T)
    {ρw : Env} (hag : ∀ z, (Ψ z).isSome = true → ρw z = viewEnv σ T.ρ z) (hρw : Ctx.holds ρw Γ') :
    EnvOK Ψ Γ' σ T :=
  ⟨henv.kind, henv.root, ⟨ρw, hag, hρw⟩⟩

/-- A store change that leaves every variable in scope pointing at what it
pointed at. -/
theorem EnvOK.store_same {Ψ : KCtx} {Γ : Ctx} {σ σ' : Store} {T : Frame} (henv : EnvOK Ψ Γ σ T)
    (h : ∀ z i, Ψ z = some i → ∀ l, T.ρ z = .ref l → σ' l = σ l) : EnvOK Ψ Γ σ' T := by
  have hview : ∀ z, (Ψ z).isSome = true → viewEnv σ' T.ρ z = viewEnv σ T.ρ z := by
    intro z hz
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hz
    simp only [viewEnv]
    cases hr : T.ρ z with
    | val _ => rfl
    | ref l => simp only [RVal.view, h z i hi l hr]
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  refine ⟨fun z i hz => ?_, henv.root, ρw, fun z hz => (hag z hz).trans (hview z hz).symm, hρw⟩
  have hk := henv.kind z i hz
  cases hki : i.kind with
  | val => rw [hki] at hk; exact hk
  | cell B =>
    rw [hki] at hk
    obtain ⟨l, v, hl, hσ⟩ := hk
    exact ⟨l, v, hl, (h z i hz l hl).trans hσ⟩
  | arr =>
    rw [hki] at hk
    obtain ⟨l, xs, hl, hσ⟩ := hk
    exact ⟨l, xs, hl, (h z i hz l hl).trans hσ⟩

/-- Binding a new variable: the frame part of the proof. -/
theorem EnvOK.bind {Ψ : KCtx} {Γ : Ctx} {σ : Store} {T : Frame} (henv : EnvOK Ψ Γ σ T)
    {ρw : Env} (hag : ∀ z, (Ψ z).isSome = true → ρw z = viewEnv σ T.ρ z) (hρw : Ctx.holds ρw Γ)
    {x : Var} (hx : Ψ x = none) (hxΓ : x ∉ Ctx.fv Γ) {r : RVal} {i : VInfo} (hk : KindAt σ i.kind r)
    (hr : ∀ ℓ, r = .ref ℓ → ∃ rt ∈ i.roots, RootAt T ℓ rt) {T₀ : RType}
    (hT : T₀.denote (ρw.set x (r.view σ)) (r.view σ)) (c : List Stmt) :
    EnvOK (Ψ.set x i) (.bind x T₀ :: Γ) σ { T with ρ := T.ρ.set x r, code := c } := by
  refine ⟨fun z j hz => ?_, fun z j ℓ hz hzℓ => ?_, ?_⟩
  · by_cases hzx : z = x
    · subst hzx
      simp only [KCtx.set_same, Option.some.injEq] at hz
      subst hz
      simpa using hk
    · rw [KCtx.set_other _ _ hzx] at hz
      show KindAt σ j.kind (T.ρ.set x r z)
      rw [REnv.set_other _ _ hzx]
      exact henv.kind z j hz
  · by_cases hzx : z = x
    · subst hzx
      simp only [KCtx.set_same, Option.some.injEq] at hz
      subst hz
      exact hr ℓ (by simpa using hzℓ)
    · rw [KCtx.set_other _ _ hzx] at hz
      have hzℓ' : T.ρ z = .ref ℓ := by simpa [REnv.set, hzx] using hzℓ
      exact henv.root z j ℓ hz hzℓ'
  · refine ⟨ρw.set x (r.view σ), fun z hz => ?_, ?_, Ctx.holds_set hxΓ hρw⟩
    · by_cases hzx : z = x
      · subst hzx; simp [viewEnv]
      · rw [KCtx.set_other _ _ hzx] at hz
        simp only [Env.set, hzx, ite_false, viewEnv, REnv.set]
        exact hag z hz
    · show T₀.denote (ρw.set x (r.view σ)) ((ρw.set x (r.view σ)) x)
      rw [Env.set_same]
      exact hT

theorem Atom.eval_set_notin {ρ : Env} {Ψ : KCtx} {x : Var} (hx : Ψ x = none) {v : Val} :
    ∀ {a : Atom}, a.inDom Ψ → a.eval (ρ.set x v) = a.eval ρ
  | .var y, h => by
    have : y ≠ x := fun he => by subst he; simp [Atom.inDom, hx] at h
    simp [Atom.eval, Env.set, this]
  | .int _, _ => rfl
  | .bool _, _ => rfl

theorem kind_ref {σ : Store} {k : Kind} {r : RVal} (hk : k ≠ .val) (h : KindAt σ k r) :
    ∃ ℓ o, r = .ref ℓ ∧ σ ℓ = some o := by
  cases k with
  | val => exact absurd rfl hk
  | cell B => obtain ⟨ℓ, v, h1, h2⟩ := h; exact ⟨ℓ, _, h1, h2⟩
  | arr => obtain ⟨ℓ, xs, h1, h2⟩ := h; exact ⟨ℓ, _, h1, h2⟩

variable {Δ₀ : Sigs} {P : Prog} {pe : PureEnv} {σ : Store} {next : Nat} {T : Frame}
  {k : List Stmt} {rest : List Frame}

/-! ## The statements that write no existing storage -/

theorem step_skip {Ψ : KCtx} {Γ : Ctx} (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T) :
    StepRes Δ₀ P σ next T k rest Ψ Γ (stepStmt P pe true σ next T .skip k rest) :=
  StepRes.code (pre := []) hpre henv (.nil (CtxLE.refl _ _))

theorem step_seq {Ψ Ψ₁ Ψ₂ : KCtx} {Γ Γ₁ Γ₂ : Ctx} {s t : Stmt} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hs : STy Δ₀ P T.fn Ψ Γ s Ψ₁ Γ₁) (ht : STy Δ₀ P T.fn Ψ₁ Γ₁ t Ψ₂ Γ₂) :
    StepRes Δ₀ P σ next T k rest Ψ₂ Γ₂ (stepStmt P pe true σ next T (.seq s t) k rest) :=
  StepRes.code (pre := [s, t]) hpre henv (.cons hs (.cons ht (.nil (CtxLE.refl _ _))))

theorem step_let {Ψ : KCtx} {Γ : Ctx} {x : Var} {e : Expr} {T₀ : RType} (hφ : FSat pe.φc Δ₀)
    (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T) (hx : Fresh Ψ Γ T.fn x) (he : HasType Δ₀ Γ e T₀)
    (hxT : x ∉ T₀.fv) (hfv : ∀ z ∈ e.fvs, (Ψ z).isSome = true) :
    StepRes Δ₀ P σ next T k rest (Ψ.set x .plain) (.bind x T₀ :: Γ)
      (stepStmt P pe true σ next T (.let_ x e) k rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  have hev : evalPure pe true e (viewEnv σ T.ρ) = e.eval pe.φc ρw := by
    simp only [evalPure, ite_true]
    exact Expr.eval_congr _ e (fun y hy => (hag y (hfv y hy)).symm)
  have hs := soundness hφ he hρw
  simp only [stepStmt, hev]
  revert hs
  cases e.eval pe.φc ρw with
  | val v =>
    intro hs
    refine .plain (pre := []) hpre.store (Changed.refl T σ) ?_ ?_ (.nil (CtxLE.refl _ _))
    · intro p hp; exact REnv.set_other _ _ (fun h => hx.2.2 (h ▸ hp))
    · exact EnvOK.bind henv hag hρw hx.1 hx.2.1 (r := .val v) (i := .plain) ⟨v, rfl⟩
        (fun _ h => by cases h) ((RType.denote_set hxT).2 hs) _
  | abort => intro _; exact .abort
  | wrong => intro hs; exact hs.elim

theorem step_varCell {Ψ : KCtx} {Γ : Ctx} {x : Var} {sl : Nat} {B : BaseTy} {a : Atom}
    (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T) (hx : Fresh Ψ Γ T.fn x) (hsl : SlotFree Ψ sl)
    (ha : AtomTy Γ a B) (hin : a.inDom Ψ) :
    StepRes Δ₀ P σ next T k rest (Ψ.set x ⟨.cell B, [.local sl], false⟩) (.bind x (selfTy B a) :: Γ)
      (stepStmt P pe true σ next T (.varCell x sl B a) k rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  have hav : a.eval ρw = a.eval (viewEnv σ T.ρ) := Atom.eval_scope hag hin
  have hty : (a.eval (viewEnv σ T.ρ)).hasTy B = true := hav ▸ ha.sound hρw
  simp only [stepStmt, hty, ite_true]
  -- the new slot is no variable's storage
  have hne : ∀ z i, Ψ z = some i → ∀ l, T.ρ z = .ref l → l ≠ .act T.act sl := by
    intro z i hz l hl he
    obtain ⟨r, hr, hat⟩ := henv.root z i l hz hl
    subst he
    cases r with
    | «local» s =>
      simp only [RootAt, Goose.Noalias.Loc.act.injEq, true_and] at hat
      subst hat
      exact hsl z i hz hr
    | param kk =>
      have := hpre.wf.older kk _ hat
      simp [Older] at this
    | glob g => simp [RootAt] at hat
  have henv' : EnvOK Ψ Γ (σ.set (.act T.act sl) (.cell B (a.eval (viewEnv σ T.ρ)))) T :=
    henv.store_same (fun z i hz l hl => Store.set_other _ _ (hne z i hz l hl))
  refine .plain (pre := []) ?_ ?_ ?_ ?_ (.nil (CtxLE.refl _ _))
  · refine ⟨fun l B' v hl => ?_, fun m s hm => ?_, fun g => ?_⟩
    · by_cases hlℓ : l = .act T.act sl
      · subst hlℓ; simp only [Store.set_same, Option.some.injEq, Obj.cell.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl; exact hty
      · rw [Store.set_other _ _ hlℓ] at hl; exact hpre.store.cells l B' v hl
    · have : (Goose.Noalias.Loc.act m s : Loc) ≠ .act T.act sl := by
        intro he; cases he; exact absurd hpre.act (by omega)
      rw [Store.set_other _ _ this]; exact hpre.store.fresh m s hm
    · obtain ⟨xs, hxs⟩ := hpre.store.globs g
      exact ⟨xs, by rw [Store.set_other _ _ (by simp)]; exact hxs⟩
  · intro l o hl
    by_cases hlℓ : l = .act T.act sl
    · subst hlℓ; exact ⟨_, Store.set_same _ _ _, fun h => absurd rfl (h sl)⟩
    · exact ⟨o, by rw [Store.set_other _ _ hlℓ, hl], fun _ => Obj.rel_refl _ _⟩
  · intro p hp; exact REnv.set_other _ _ (fun h => hx.2.2 (h ▸ hp))
  · have hagw : ∀ z, (Ψ z).isSome = true →
        ρw z = viewEnv (σ.set (.act T.act sl) (.cell B (a.eval (viewEnv σ T.ρ)))) T.ρ z := by
      intro z hz; rw [hag z hz]
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hz
      simp only [viewEnv]
      cases hr : T.ρ z with
      | val _ => rfl
      | ref l => exact (RVal.view_set_other _ (fun l' h => by cases h; exact hne z i hi l hr)).symm
    refine EnvOK.bind henv' hagw hρw hx.1 hx.2.1 (r := .ref (.act T.act sl))
      (i := ⟨.cell B, [.local sl], false⟩) ⟨.act T.act sl, a.eval (viewEnv σ T.ρ), rfl, Store.set_same _ _ _⟩
      (fun ℓ h => ⟨.local sl, by simp, by cases h; rfl⟩) ?_ _
    simp only [RVal.view, Store.set_same, Obj.view]
    have h1 : (a.eval (ρw.set x (a.eval (viewEnv σ T.ρ)))).hasTy B = true := by
      rw [Atom.eval_set_notin hx.1 hin]; exact ha.sound hρw
    have h2 := selfTy_sound h1
    rw [Atom.eval_set_notin hx.1 hin, hav] at h2
    exact h2

/-- Allocating slot `sl` of the activation: no variable in scope is
disturbed, the store stays well formed, and the change is the
activation's own. -/
theorem alloc_facts {Ψ : KCtx} {Γ : Ctx} {sl : Nat} {o : Obj} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hsl : SlotFree Ψ sl)
    (ho : ∀ B v, o = .cell B v → v.hasTy B = true) :
    StoreOK (σ.set (.act T.act sl) o) next ∧ Changed T σ (σ.set (.act T.act sl) o) ∧
    EnvOK Ψ Γ (σ.set (.act T.act sl) o) T ∧
    ∀ ρw : Env, (∀ z, (Ψ z).isSome = true → ρw z = viewEnv σ T.ρ z) →
      ∀ z, (Ψ z).isSome = true → ρw z = viewEnv (σ.set (.act T.act sl) o) T.ρ z := by
  have hne : ∀ z i, Ψ z = some i → ∀ l, T.ρ z = .ref l → l ≠ .act T.act sl := by
    intro z i hz l hl he
    obtain ⟨r, hr, hat⟩ := henv.root z i l hz hl
    subst he
    cases r with
    | «local» s =>
      simp only [RootAt, Goose.Noalias.Loc.act.injEq, true_and] at hat
      subst hat
      exact hsl z i hz hr
    | param kk =>
      have := hpre.wf.older kk _ hat
      simp [Older] at this
    | glob g => simp [RootAt] at hat
  refine ⟨⟨fun l B' v hl => ?_, fun m s hm => ?_, fun g => ?_⟩, fun l o' hl => ?_,
    henv.store_same (fun z i hz l hl => Store.set_other _ _ (hne z i hz l hl)), fun ρw hag z hz => ?_⟩
  · by_cases hlℓ : l = .act T.act sl
    · subst hlℓ; simp only [Store.set_same, Option.some.injEq] at hl
      exact ho B' v hl
    · rw [Store.set_other _ _ hlℓ] at hl; exact hpre.store.cells l B' v hl
  · have : (Goose.Noalias.Loc.act m s : Loc) ≠ .act T.act sl := by
      intro he; cases he; exact absurd hpre.act (by omega)
    rw [Store.set_other _ _ this]; exact hpre.store.fresh m s hm
  · obtain ⟨xs, hxs⟩ := hpre.store.globs g
    exact ⟨xs, by rw [Store.set_other _ _ (by simp)]; exact hxs⟩
  · by_cases hlℓ : l = .act T.act sl
    · subst hlℓ; exact ⟨_, Store.set_same _ _ _, fun h => absurd rfl (h sl)⟩
    · exact ⟨o', by rw [Store.set_other _ _ hlℓ, hl], fun _ => Obj.rel_refl _ _⟩
  · rw [hag z hz]
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hz
    simp only [viewEnv]
    cases hr : T.ρ z with
    | val _ => rfl
    | ref l => exact (RVal.view_set_other _ (fun l' h => by cases h; exact hne z i hi l hr)).symm

theorem step_varArr {Ψ : KCtx} {Γ : Ctx} {x : Var} {sl : Nat} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hx : Fresh Ψ Γ T.fn x) (hsl : SlotFree Ψ sl) :
    StepRes Δ₀ P σ next T k rest (Ψ.set x ⟨.arr, [.local sl], false⟩)
      (.bind x ⟨.slice, .eq .lenvv (.const 0)⟩ :: Γ) (stepStmt P pe true σ next T (.varArr x sl) k rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  obtain ⟨hst, hch, henv', hagw⟩ := alloc_facts (o := .arr []) hpre henv hsl (fun _ _ h => by cases h)
  simp only [stepStmt]
  refine .plain (pre := []) hst hch ?_ ?_ (.nil (CtxLE.refl _ _))
  · intro p hp; exact REnv.set_other _ _ (fun h => hx.2.2 (h ▸ hp))
  · refine EnvOK.bind henv' (hagw ρw hag) hρw hx.1 hx.2.1 (r := .ref (.act T.act sl))
      (i := ⟨.arr, [.local sl], false⟩) ⟨.act T.act sl, [], rfl, Store.set_same _ _ _⟩
      (fun ℓ h => ⟨.local sl, by simp, by cases h; rfl⟩) ?_ _
    simp [RVal.view, Obj.view, RType.denote, Val.hasTy, Pred.denote, ITerm.denote, Val.len]

theorem step_glob {Ψ : KCtx} {Γ : Ctx} {x : Var} {g : Nat} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hx : Fresh Ψ Γ T.fn x) :
    StepRes Δ₀ P σ next T k rest (Ψ.set x ⟨.arr, [.glob g], false⟩) (.bind x (.plain .slice) :: Γ)
      (stepStmt P pe true σ next T (.glob x g) k rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  obtain ⟨xs, hxs⟩ := hpre.store.globs g
  simp only [stepStmt, hxs]
  refine .plain (pre := []) hpre.store (Changed.refl T σ) ?_ ?_ (.nil (CtxLE.refl _ _))
  · intro p hp; exact REnv.set_other _ _ (fun h => hx.2.2 (h ▸ hp))
  · refine EnvOK.bind henv hag hρw hx.1 hx.2.1 (r := .ref (.glob g))
      (i := ⟨.arr, [.glob g], false⟩) ⟨.glob g, xs, rfl, hxs⟩
      (fun ℓ h => ⟨.glob g, by simp, by cases h; rfl⟩) ?_ _
    simp [RVal.view, hxs, Obj.view, RType.denote, RType.plain, Val.hasTy, Pred.denote]

theorem step_bindRef {Ψ : KCtx} {Γ : Ctx} {x y : Var} {rb : Bool} {i : VInfo} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hx : Fresh Ψ Γ T.fn x) (hy : Ψ y = some i) (hk : i.kind ≠ .val) :
    StepRes Δ₀ P σ next T k rest (Ψ.set x ⟨i.kind, i.roots, rb⟩)
      (.bind x (selfTy i.kind.base (.var y)) :: Γ) (stepStmt P pe true σ next T (.bindRef x y rb) k rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  have hki := henv.kind y i hy
  obtain ⟨ℓ, o, hρy, _⟩ := kind_ref hk hki
  simp only [stepStmt, hρy]
  have hyx : y ≠ x := fun he => by subst he; rw [hx.1] at hy; cases hy
  refine .plain (pre := []) hpre.store (Changed.refl T σ) ?_ ?_ (.nil (CtxLE.refl _ _))
  · intro p hp; exact REnv.set_other _ _ (fun h => hx.2.2 (h ▸ hp))
  · refine EnvOK.bind henv hag hρw hx.1 hx.2.1 (r := .ref ℓ) (i := ⟨i.kind, i.roots, rb⟩)
      (hρy ▸ hki) (fun l h => by cases h; exact henv.root y i ℓ hy hρy) ?_ _
    have hval : (Atom.var y).eval (ρw.set x ((RVal.ref ℓ).view σ)) = (RVal.ref ℓ).view σ := by
      simp only [Atom.eval, Env.set, hyx, ite_false]
      rw [hag y (by simp [hy])]
      simp [viewEnv, hρy]
    have h1 := selfTy_sound (B := i.kind.base) (a := .var y) (ρ := ρw.set x ((RVal.ref ℓ).view σ))
      (by rw [hval]; exact hρy ▸ KindAt.hasTy hpre.store.cells hk hki)
    rw [hval] at h1
    exact h1

theorem step_ite {Ψ Ψ' : KCtx} {Γ Γ' : Ctx} {c : Atom} {s t : Stmt} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hc : AtomTy Γ c .bool) (hin : c.inDom Ψ)
    (hs : STy Δ₀ P T.fn Ψ (.cond c.pred :: Γ) s Ψ' Γ')
    (ht : STy Δ₀ P T.fn Ψ (.cond (.not c.pred) :: Γ) t Ψ' Γ') :
    StepRes Δ₀ P σ next T k rest Ψ' Γ' (stepStmt P pe true σ next T (.ite c s t) k rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  have hcv : c.eval ρw = c.eval (viewEnv σ T.ρ) := Atom.eval_scope hag hin
  obtain ⟨b, hb⟩ := Val.hasTy_bool.1 (hc.sound hρw)
  rw [hcv] at hb
  simp only [stepStmt, hb]
  cases b with
  | true =>
    refine StepRes.code (pre := [s]) hpre (henv.with_holds hag (Γ' := .cond c.pred :: Γ) ⟨?_, hρw⟩)
      (SeqTy.one hs)
    show c.pred.denote ρw _
    rw [Atom.pred_denote, hcv, hb]; rfl
  | false =>
    refine StepRes.code (pre := [t]) hpre
      (henv.with_holds hag (Γ' := .cond (.not c.pred) :: Γ) ⟨?_, hρw⟩) (SeqTy.one ht)
    show ¬ c.pred.denote ρw _
    rw [Atom.pred_denote, hcv, hb]; simp

theorem step_loop {Ψ : KCtx} {I : Ctx} {t : Var} {e : Expr} {T₀ : RType} {body : Stmt}
    (hφ : FSat pe.φc Δ₀) (hpre : Pre σ next T) (henv : EnvOK Ψ I σ T) (ht : Fresh Ψ I T.fn t)
    (he : HasType Δ₀ I e T₀) (hT : T₀.base = .bool) (htT : t ∉ T₀.fv)
    (hfv : ∀ z ∈ e.fvs, (Ψ z).isSome = true) (hIfv : ∀ z ∈ Ctx.fv I, (Ψ z).isSome = true)
    (hbody : STy Δ₀ P T.fn (Ψ.set t .plain) (.cond (.bvar t) :: .bind t T₀ :: I) body Ψ I) :
    StepRes Δ₀ P σ next T k rest (Ψ.set t .plain) (.cond (.not (.bvar t)) :: .bind t T₀ :: I)
      (stepStmt P pe true σ next T (.loop t e I body) k rest) := by
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  have hI : Ctx.holds (viewEnv σ T.ρ) I :=
    (Ctx.holds_congr I (fun y hy => hag y (hIfv y hy))).1 hρw
  have hev : evalPure pe true e (viewEnv σ T.ρ) = e.eval pe.φc ρw := by
    simp only [evalPure, ite_true]
    exact Expr.eval_congr _ e (fun y hy => (hag y (hfv y hy)).symm)
  have hs := soundness hφ he hρw
  have hloop : STy Δ₀ P T.fn Ψ I (.loop t e I body) (Ψ.set t .plain)
      (.cond (.not (.bvar t)) :: .bind t T₀ :: I) := .loop ht he hT htT hfv hIfv hbody
  simp only [stepStmt, hI, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
    ite_false, hev]
  revert hs
  cases e.eval pe.φc ρw with
  | val v =>
    intro hs
    obtain ⟨b, rfl⟩ := Val.hasTy_bool.1 (hT ▸ hs.1)
    have henvt := EnvOK.bind henv hag hρw ht.1 ht.2.1 (r := .val (.bool b)) (i := .plain)
      ⟨_, rfl⟩ (fun _ h => by cases h) ((RType.denote_set htT).2 hs)
    obtain ⟨ρt, hagt, hρt⟩ := (henvt []).holds
    have hρt' : Ctx.holds ρt (.bind t T₀ :: I) := hρt
    have htv : ρt t = .bool b := by
      rw [hagt t (by simp)]; simp [viewEnv, RVal.view]
    cases b with
    | true =>
      refine .plain (pre := [body, .loop t e I body]) hpre.store (Changed.refl T σ) ?_
        ((henvt _).with_holds hagt (Γ' := .cond (.bvar t) :: .bind t T₀ :: I) ⟨?_, hρt'⟩)
        (.cons hbody (.cons hloop (.nil (CtxLE.refl _ _))))
      · intro p hp; exact REnv.set_other _ _ (fun h => ht.2.2 (h ▸ hp))
      · show (ρt t).toBool = true; rw [htv]; rfl
    | false =>
      refine .plain (pre := []) hpre.store (Changed.refl T σ) ?_
        ((henvt _).with_holds hagt (Γ' := .cond (.not (.bvar t)) :: .bind t T₀ :: I) ⟨?_, hρt'⟩)
        (.nil (CtxLE.refl _ _))
      · intro p hp; exact REnv.set_other _ _ (fun h => ht.2.2 (h ▸ hp))
      · show ¬ (ρt t).toBool = true; rw [htv]; simp
  | abort => intro _; exact .abort
  | wrong => intro hs; exact hs.elim

end Goose.Ref
