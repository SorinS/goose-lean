import Goose.Ref.Write

/-!
# λG with a store: calls

A call begins an activation of the callee, with a new number, its
parameters bound to the arguments (a reference argument passes the
caller's reference: the callee writes the caller's storage), and the store
at entry recorded.

What is proved (`step_call`): the arguments meet the callee's kinds and
refinements, so the checked call does not go wrong and the callee starts
well typed; the callee's permissions are within the caller's on every
location that exists; and whatever store the callee may leave (`Allowed`)
and whatever result in its refinement, the caller resumes in the call
rule's context. The last is the frame argument for calls: a variable the
rule did not rename refers to storage the callee may not change.
-/

namespace Goose.Ref

open Goose.Core

/-! ## Arguments -/

theorem ArgsOK.length {Ψ : KCtx} {Γ : Ctx} {fr : FnDef} {σ : Var → Atom} :
    ∀ {as : List Arg} {ps : List Param}, ArgsOK Ψ Γ fr σ as ps → as.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [ArgsOK.length h]

theorem ArgsOK.get {Ψ : KCtx} {Γ : Ctx} {fr : FnDef} {σ : Var → Atom} :
    ∀ {as : List Arg} {ps : List Param} {k : Nat} {a : Arg} {p : Param}, ArgsOK Ψ Γ fr σ as ps →
      as[k]? = some a → ps[k]? = some p → ArgOK Ψ Γ fr σ a p
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _ => h.elim
  | a' :: as, p' :: ps, 0, a, p, ⟨h1, _⟩, ha, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hp
    subst ha hp; exact h1
  | _ :: _, _ :: _, k + 1, _, _, ⟨_, h2⟩, ha, hp => by
    simp only [List.getElem?_cons_succ] at ha hp
    exact ArgsOK.get h2 ha hp

theorem ArgsOK.mem {Ψ : KCtx} {Γ : Ctx} {fr : FnDef} {σ : Var → Atom} :
    ∀ {as : List Arg} {ps : List Param}, ArgsOK Ψ Γ fr σ as ps → ∀ a ∈ as, ∃ p, ArgOK Ψ Γ fr σ a p
  | [], [], _, _, h => by simp at h
  | _ :: _, p :: _, ⟨h1, h2⟩, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨p, h1⟩
    · exact ArgsOK.mem h2 a ha

/-- An argument that is a value is no reference. -/
theorem argVal_ref {σ : Store} {ρ : REnv} {args : List Arg} {k : Nat} {ℓ : Loc}
    (h : (args.map (argVal σ ρ))[k]? = some (.ref ℓ)) : ∃ y, args[k]? = some (.ref y) ∧ ρ y = .ref ℓ := by
  rw [List.getElem?_map] at h
  cases ha : args[k]? with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    simp only [Option.map_some, Option.some.injEq] at h
    cases a with
    | val _ => cases h
    | ref y => exact ⟨y, rfl, h⟩

/-- Two association lists built from the same list agree where their
entries do. -/
theorem lookupD_zip_map₂ {α β γ δ : Type} (f : α → δ) (g : β → δ) (h₁ : γ → α) (h₂ : γ → β)
    {d₁ : α} {d₂ : β} (hd : f d₁ = g d₂) :
    ∀ (ns : List Var) (as : List γ), (∀ a ∈ as, f (h₁ a) = g (h₂ a)) → ∀ w,
      f (lookupD d₁ (ns.zip (as.map h₁)) w) = g (lookupD d₂ (ns.zip (as.map h₂)) w)
  | [], _, _, _ => hd
  | _ :: _, [], _, _ => hd
  | n :: ns, a :: as, h, w => by
    simp only [List.map_cons, List.zip_cons_cons, lookupD]
    split
    · exact h a (List.mem_cons_self ..)
    · exact lookupD_zip_map₂ f g h₁ h₂ hd ns as (fun b hb => h b (List.mem_cons_of_mem _ hb)) w

/-- The callee's environment, read through the caller's substitution, is
its parameter environment: the caller's view of the signature is the
callee's. -/
theorem substOf_paramEnv {σ : Store} {d : FnDef} {ρw : Env} {args : List Arg} {pv : List RVal}
    (hpv : pv = args.map (argVal σ ρ₀)) (h : ∀ a ∈ args, a.atom.eval ρw = (argVal σ ρ₀ a).view σ) :
    (fun w => (substOf d.pnames (args.map Arg.atom) w).eval ρw) = paramEnv σ d pv := by
  funext w
  subst hpv
  exact lookupD_zip_map₂ (Atom.eval ρw) (RVal.view σ) Arg.atom (argVal σ ρ₀) rfl d.pnames args h w

/-- The arguments of a well-typed call put the callee's parameters in their
refinements, in its parameter environment. -/
theorem ArgsOK.holds {Ψ : KCtx} {Γ : Ctx} {fr : FnDef} {σ : Var → Atom} {ρ ρf : Env}
    (hρ : Ctx.holds ρ Γ) (hσ : (fun y => (σ y).eval ρ) = ρf)
    (hty : ∀ y i, Ψ y = some i → i.kind ≠ .val → (ρ y).hasTy i.kind.base = true) :
    ∀ {as : List Arg} {ps : List Param}, ArgsOK Ψ Γ fr σ as ps →
      (∀ x a, (x, a) ∈ (ps.map Param.name).zip as → ρf x = a.atom.eval ρ) →
      Ctx.holds ρf (ps.map fun p => .bind p.name p.ty)
  | [], [], _, _ => trivial
  | a :: as, p :: ps, ⟨hap, hrest⟩, hx => by
    refine ⟨?_, ArgsOK.holds hρ hσ hty hrest (fun y b hm => hx y b (by
      simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm))⟩
    show p.ty.denote ρf (ρf p.name)
    rw [hx p.name a (by simp)]
    cases a with
    | val b =>
      obtain ⟨_, _, hat, hsub⟩ := hap
      have h1 := hsub.2 ρ (b.eval ρ) hρ (selfTy_sound (hat.sound hρ))
      rw [RType.denote_subst, hσ] at h1
      exact h1
    | ref y =>
      obtain ⟨i, hy, hk, hkv, _, hsub⟩ := hap
      have h1 := hsub.2 ρ (ρ y) hρ (selfTy_sound (a := .var y) (hk ▸ hty y i hy (hk ▸ hkv)))
      rw [RType.denote_subst, hσ] at h1
      exact h1

theorem mem_zip_of_getElem? {α β : Type} :
    ∀ {l₁ : List α} {l₂ : List β} {k : Nat} {a : α} {b : β}, l₁[k]? = some a → l₂[k]? = some b →
      (a, b) ∈ l₁.zip l₂
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | a' :: l₁, b' :: l₂, 0, a, b, h₁, h₂ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
    subst h₁ h₂; simp
  | _ :: l₁, _ :: l₂, k + 1, a, b, h₁, h₂ => by
    simp only [List.getElem?_cons_succ] at h₁ h₂
    simp only [List.zip_cons_cons]
    exact List.mem_cons_of_mem _ (mem_zip_of_getElem? h₁ h₂)

/-- What `initK` says of a variable: it is parameter `j`. -/
theorem initK_some : ∀ {ps : List Param} {k0 : Nat} {z : Var} {i : VInfo}, initK ps k0 z = some i →
    ∃ j p, ps[j]? = some p ∧ p.name = z ∧
      i = ⟨p.kind, if p.kind = .val then [] else [.param (k0 + j)], false⟩
  | [], _, _, _, h => by simp [initK] at h
  | p :: ps, k0, z, i, h => by
    simp only [initK] at h
    by_cases hz : z = p.name
    · simp only [hz, ite_true, Option.some.injEq] at h
      exact ⟨0, p, rfl, hz.symm, by rw [← h]; simp⟩
    · simp only [hz, ite_false] at h
      obtain ⟨j, q, hq, hn, hi⟩ := initK_some h
      exact ⟨j + 1, q, by simpa using hq, hn, by rw [hi, show k0 + 1 + j = k0 + (j + 1) by omega]⟩

theorem initK_isSome_of_mem : ∀ {ps : List Param} {k0 : Nat} {z : Var}, z ∈ ps.map Param.name →
    (initK ps k0 z).isSome = true
  | [], _, _, h => by simp at h
  | p :: ps, k0, z, h => by
    simp only [initK]
    by_cases hz : z = p.name
    · simp [hz]
    · simp only [hz, ite_false]
      simp only [List.map_cons, List.mem_cons, hz, false_or] at h
      exact initK_isSome_of_mem h

theorem kindOK_of_KindAt {σ : Store} {k : Kind} {r : RVal} (h : KindAt σ k r) : kindOK σ k r = true := by
  cases k with
  | val => obtain ⟨v, rfl⟩ := h; rfl
  | cell B => obtain ⟨ℓ, v, rfl, hσ⟩ := h; simp [kindOK, hσ]
  | arr => obtain ⟨ℓ, xs, rfl, hσ⟩ := h; simp [kindOK, hσ]

theorem ArgsOK.kinds {Ψ : KCtx} {Γ : Ctx} {fr : FnDef} {sb : Var → Atom} {σ : Store} {ρ : REnv}
    (hk : ∀ y i, Ψ y = some i → KindAt σ i.kind (ρ y)) :
    ∀ {as : List Arg} {ps : List Param}, ArgsOK Ψ Γ fr sb as ps →
      (ps.zip (as.map (argVal σ ρ))).all (fun q => kindOK σ q.1.kind q.2) = true
  | [], [], _ => rfl
  | a :: as, p :: ps, ⟨hap, hrest⟩ => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ArgsOK.kinds hk hrest⟩
    cases a with
    | val b => obtain ⟨hpk, _⟩ := hap; rw [hpk]; rfl
    | ref y =>
      obtain ⟨i, hy, hki, _⟩ := hap
      have := hk y i hy
      rw [hki] at this
      exact kindOK_of_KindAt this

variable {Δ₀ : Sigs} {P : Prog} {pe : PureEnv} {σ : Store} {next : Nat} {T : Frame}
  {kc : List Stmt} {rest : List Frame}

/-- The callee's activation. -/
def calleeFrame (σ : Store) (next : Nat) (T : Frame) (d : FnDef) (args : List Arg) (x : Var)
    (site : List Goose.Noalias.SRoot) : Frame :=
  ⟨next, d, args.map (argVal σ T.ρ), bindR d.pnames (args.map (argVal σ T.ρ)), [d.body], x, σ,
    Goose.Noalias.argOK T.ok site⟩

/-- The argument at index `k` meets the callee's parameter `k`, and binds
what its kind says. -/
theorem call_arg {Ψ : KCtx} {Γ : Ctx} {d : FnDef} {args : List Arg} {sb : Var → Atom}
    (henv : EnvOK Ψ Γ σ T) (hargs : ArgsOK Ψ Γ T.fn sb args d.params) {k : Nat} {p : Param}
    (hp : d.params[k]? = some p) :
    ∃ a, args[k]? = some a ∧ ArgOK Ψ Γ T.fn sb a p ∧
      (args.map (argVal σ T.ρ))[k]? = some (argVal σ T.ρ a) ∧ KindAt σ p.kind (argVal σ T.ρ a) := by
  have hk : k < args.length := by
    rw [hargs.length]; exact (List.getElem?_eq_some_iff.mp hp).1
  refine ⟨args[k], List.getElem?_eq_getElem hk, ?_, by simp [hk], ?_⟩
  · exact hargs.get (List.getElem?_eq_getElem hk) hp
  · have hap := hargs.get (List.getElem?_eq_getElem hk) hp
    cases ha : args[k] with
    | val b =>
      rw [ha] at hap
      obtain ⟨hpk, _⟩ := hap
      rw [hpk]; exact ⟨_, rfl⟩
    | ref y =>
      rw [ha] at hap
      obtain ⟨i, hy, hki, _, _, _⟩ := hap
      rw [← hki]; exact henv.kind y i hy

/-- The callee starts well typed. -/
theorem call_top {Ψ : KCtx} {Γ : Ctx} {f : FName} {d : FnDef} {args : List Arg} {x : Var}
    {site : List Goose.Noalias.SRoot} (hP : ProgOK Δ₀ P) (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hd : P f = some d)
    (hargs : ArgsOK Ψ Γ T.fn (substOf d.pnames (args.map Arg.atom)) args d.params)
    (hentry : Ctx.holds (paramEnv σ d (args.map (argVal σ T.ρ))) d.sigCtx) :
    TopOK Δ₀ P σ (calleeFrame σ next T d args x site) := by
  have hfn : FnOK Δ₀ P d := hP f d hd
  have hlen : (args.map (argVal σ T.ρ)).length = d.params.length := by simp [hargs.length]
  have hbind : ∀ (j : Nat) (p : Var) (r : RVal), d.pnames[j]? = some p → (args.map (argVal σ T.ρ))[j]? = some r →
      bindR d.pnames (args.map (argVal σ T.ρ)) p = r := by
    intro j p r hp hr
    exact lookupD_zip_nodup _ hfn.nodup (mem_zip_of_getElem? hp hr)
  refine ⟨hfn, ⟨fun j p r hp hr => hbind j p r hp hr, hlen, fun j ℓ hj => ?_,
    fun m s hm => hpre.store.fresh m s hm⟩, initK d.params 0, d.sigCtx, ⟨?_, ?_, ?_⟩, hfn.body⟩
  · obtain ⟨y, hy, hρy⟩ := argVal_ref hj
    have hk : j < d.params.length := by
      rw [← hargs.length]; exact (List.getElem?_eq_some_iff.mp hy).1
    have hap := hargs.get hy (List.getElem?_eq_getElem hk)
    obtain ⟨i, hyi, _⟩ := hap
    obtain ⟨r, _, hat⟩ := henv.root y i ℓ hyi hρy
    have hlive := RootAt.live hpre.wf hat
    have hact := hpre.act
    cases ℓ with
    | act b s => simp only [Goose.Noalias.Loc.live] at hlive; simp only [Older, calleeFrame]; omega
    | glob _ => trivial
    | stat _ => trivial
  · intro z i hz
    obtain ⟨j, p, hp, hn, hi⟩ := initK_some hz
    subst hi
    obtain ⟨a, _, _, hpv, hka⟩ := call_arg henv hargs hp
    show KindAt σ p.kind (bindR d.pnames (args.map (argVal σ T.ρ)) z)
    rw [hbind j z _ (by simp [FnDef.pnames, hp, hn]) hpv]
    exact hka
  · intro z i ℓ hz hzℓ
    obtain ⟨j, p, hp, hn, hi⟩ := initK_some hz
    subst hi
    obtain ⟨a, _, hap, hpv, _⟩ := call_arg henv hargs hp
    have hzv : bindR d.pnames (args.map (argVal σ T.ρ)) z = argVal σ T.ρ a :=
      hbind j z _ (by simp [FnDef.pnames, hp, hn]) hpv
    change bindR d.pnames (args.map (argVal σ T.ρ)) z = .ref ℓ at hzℓ
    rw [hzv] at hzℓ
    cases a with
    | val b => cases hzℓ
    | ref y =>
      obtain ⟨_, _, _, hkv, _, _⟩ := hap
      refine ⟨.param j, by simp [hkv], ?_⟩
      show (args.map (argVal σ T.ρ))[j]? = some (.ref ℓ)
      rw [hpv, hzℓ]
  · exact ⟨_, fun _ _ => rfl, hentry⟩

/-- The callee may do no more than the caller to anything that exists. -/
theorem call_perm {Ψ : KCtx} {Γ : Ctx} {d : FnDef} {args : List Arg} {x : Var}
    {site : List Goose.Noalias.SRoot} {sb : Var → Atom} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hargs : ArgsOK Ψ Γ T.fn sb args d.params)
    (hgm : d.gmode.le T.fn.gmode = true) :
    ∀ ℓ, (σ ℓ).isSome = true →
      ((calleeFrame σ next T d args x site).permOf ℓ).le (T.permOf ℓ) = true := by
  intro ℓ hℓ
  unfold Frame.permOf
  refine Mode.max_le ?_ (Mode.max_le ?_ ?_)
  · cases ℓ with
    | act b s =>
      simp only [ownMode, calleeFrame]
      by_cases hb : b = next
      · subst hb; rw [hpre.store.fresh _ s (Nat.le_refl _)] at hℓ; cases hℓ
      · simp only [hb, ite_false]; exact Mode.keep_le _
    | glob _ => exact Mode.keep_le _
    | stat _ => exact Mode.keep_le _
  · cases ℓ with
    | glob g =>
      simp only [globMode, calleeFrame]
      exact Mode.le_trans hgm (Mode.le_trans (Mode.le_max_left _ _) (Mode.le_max_right _ _))
    | act _ _ => exact Mode.keep_le _
    | stat _ => exact Mode.keep_le _
  · apply pmode_le
    intro k m hk hm
    obtain ⟨y, hy, hρy⟩ := argVal_ref hk
    have hkl : k < d.params.length := by
      rw [← hargs.length]; exact (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨p, hp⟩ : ∃ p, d.params[k]? = some p := ⟨_, List.getElem?_eq_getElem hkl⟩
    have hap := hargs.get hy hp
    obtain ⟨i, hyi, _, _, hperm, _⟩ := hap
    have hmp : m = p.mode := by
      simp only [calleeFrame, List.getElem?_map, hp, Option.map_some, Option.some.injEq] at hm
      exact hm.symm
    subst hmp
    obtain ⟨r, hr, hat⟩ := henv.root y i ℓ hyi hρy
    exact permits_le_permOf hpre.wf.plen hat (List.all_eq_true.mp hperm r hr)

theorem Obj.rel_shape {m : Mode} {o o' : Obj} (h : Obj.rel m o o') :
    (∀ B v, o = .cell B v → ∃ v', o' = .cell B v') ∧ (∀ xs, o = .arr xs → ∃ ys, o' = .arr ys) := by
  refine ⟨fun B v ho => ?_, fun xs ho => ?_⟩ <;> subst ho <;> cases m <;> simp only [Obj.rel] at h
  · exact ⟨v, h⟩
  · exact ⟨v, h⟩
  · exact h
  · exact ⟨xs, h⟩
  · obtain ⟨ys, h, _⟩ := h; exact ⟨ys, h⟩
  · exact h

theorem Obj.rel_len {m : Mode} {o o' : Obj} (h : Obj.rel m o o') (hm : m.le .grow = true) :
    o.view.len ≤ o'.view.len := by
  cases m with
  | any => simp [Mode.le, Mode.rank] at hm
  | keep => simp only [Obj.rel] at h; subst h; exact Int.le_refl _
  | grow =>
    cases o with
    | cell B v => simp only [Obj.rel] at h; subst h; exact Int.le_refl _
    | arr xs =>
      simp only [Obj.rel] at h
      obtain ⟨ys, rfl, hle⟩ := h
      simp only [Obj.view, Val.len_slice]; omega

/-- Kinds survive what a callee may do. -/
theorem KindAt.of_allowed {C : Frame} {σ σ' : Store} (hA : Allowed C σ') (hent : C.entry = σ)
    {k : Kind} {r : RVal} (h : KindAt σ k r) : KindAt σ' k r := by
  cases k with
  | val => exact h
  | cell B =>
    obtain ⟨ℓ, v, rfl, hσ⟩ := h
    obtain ⟨o', h1, h2⟩ := hA ℓ _ (hent ▸ hσ)
    obtain ⟨v', rfl⟩ := (Obj.rel_shape h2).1 B v rfl
    exact ⟨ℓ, v', rfl, h1⟩
  | arr =>
    obtain ⟨ℓ, xs, rfl, hσ⟩ := h
    obtain ⟨o', h1, h2⟩ := hA ℓ _ (hent ▸ hσ)
    obtain ⟨ys, rfl⟩ := (Obj.rel_shape h2).2 xs rfl
    exact ⟨ℓ, ys, rfl, h1⟩

theorem Mode.le_keep_of {m : Mode} (h : m ≠ .keep → False) : m.le .keep = true := by
  cases m
  · rfl
  · exact (h (by simp)).elim
  · exact (h (by simp)).elim

/-- A variable the call rule did not rename refers to storage the callee
may not change. -/
theorem call_keep {Ψ : KCtx} {Γ : Ctx} {d : FnDef} {args : List Arg} {x : Var}
    {site : List Goose.Noalias.SRoot} {sb : Var → Atom} {A : List (Var × Var)} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) (hargs : ArgsOK Ψ Γ T.fn sb args d.params)
    (hcov : Covers Ψ A (fun i => i.kind ≠ .val ∧ mayWrite Ψ d args i)) {z : Var} {j : VInfo}
    {ℓ : Loc} (hz : Ψ z = some j) (hzA : z ∉ A.map Prod.fst) (hzℓ : T.ρ z = .ref ℓ) :
    (calleeFrame σ next T d args x site).permOf ℓ = .keep := by
  have hkz := henv.kind z j hz
  rw [hzℓ] at hkz
  have hjv : j.kind ≠ .val := by
    intro he; rw [he] at hkz; obtain ⟨_, h⟩ := hkz; cases h
  obtain ⟨r, hr, hat⟩ := henv.root z j ℓ hz hzℓ
  apply Mode.le_keep
  unfold Frame.permOf
  refine Mode.max_le ?_ (Mode.max_le ?_ ?_)
  · have hlive := RootAt.live hpre.wf hat
    have hact := hpre.act
    cases ℓ with
    | act b s =>
      simp only [Goose.Noalias.Loc.live] at hlive
      have : b ≠ next := by omega
      simp only [ownMode, calleeFrame, this, ite_false]; rfl
    | glob _ => rfl
    | stat _ => rfl
  · cases ℓ with
    | glob g =>
      simp only [globMode, calleeFrame]
      apply Mode.le_keep_of
      intro hne
      apply hzA
      refine hcov z j hz ⟨hjv, Or.inr ⟨hne, ?_, r, hr, fun s he => ?_⟩⟩
      · obtain ⟨xs, hxs⟩ := hpre.store.globs g
        cases hk : j.kind with
        | val => exact absurd hk hjv
        | arr => rfl
        | cell B =>
          rw [hk] at hkz
          obtain ⟨l, v, hl, hσ⟩ := hkz
          cases hl; rw [hxs] at hσ; cases hσ
      · subst he; simp [RootAt] at hat
    | act _ _ => rfl
    | stat _ => rfl
  · apply pmode_le
    intro k m hk hm
    apply Mode.le_keep_of
    intro hne
    obtain ⟨y, hy, hρy⟩ := argVal_ref hk
    have hkl : k < d.params.length := by
      rw [← hargs.length]; exact (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨p, hp⟩ : ∃ p, d.params[k]? = some p := ⟨_, List.getElem?_eq_getElem hkl⟩
    obtain ⟨i, hyi, hki, _, _, _⟩ := hargs.get hy hp
    have hmp : m = p.mode := by
      simp only [calleeFrame, List.getElem?_map, hp, Option.map_some, Option.some.injEq] at hm
      exact hm.symm
    apply hzA
    refine hcov z j hz ⟨hjv, Or.inl ⟨k, y, i, hy, hyi, ?_, ?_, ?_⟩⟩
    · have hky := henv.kind y i hyi
      rw [hρy] at hky
      exact (KindAt.same_loc hky hkz)
    · rw [(params_mode_get hp).2, ← hmp]; exact hne
    · cases ha : rootsApart j.roots i.roots with
      | false => rfl
      | true => exact (loc_ne_of_apart hpre.wf ⟨r, hr, hat⟩ (henv.root y i ℓ hyi hρy) ha).elim

theorem notin_fv_callBridges {d : FnDef} {A : List (Var × Var)} {y : Var} (hy : y ∉ A.map Prod.fst)
    (hy' : y ∉ A.map Prod.snd) : y ∉ Ctx.fv (callBridges d A) := by
  unfold callBridges
  split
  · exact notin_fv_growBridges hy hy'
  · simp [Ctx.fv]

/-- **The caller resumes.** Whatever store the callee may leave and whatever
result in its refinement, the caller's state satisfies the call rule's
context. -/
theorem call_post {Ψ : KCtx} {Γ : Ctx} {x : Var} {args : List Arg} {site : List Goose.Noalias.SRoot}
    {d : FnDef} {A : List (Var × Var)} (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T)
    (hargs : ArgsOK Ψ Γ T.fn (substOf d.pnames (args.map Arg.atom)) args d.params)
    (hx : Fresh Ψ Γ T.fn x) (hxA : x ∉ A.map Prod.snd)
    (hcov : Covers Ψ A (fun i => i.kind ≠ .val ∧ mayWrite Ψ d args i))
    (hg : GhostsOK Ψ Γ T.fn.pnames A) :
    ∀ σ', Allowed (calleeFrame σ next T d args x site) σ' → CellsOK σ' →
      ∀ v, d.ret.denote (paramEnv σ' d (args.map (argVal σ T.ρ))) v →
        EnvOK (Ψ.set x .plain)
          (.bind x (d.ret.subst (substOf d.pnames (args.map fun a => (a.rename A).atom))) ::
            callBridges d A ++ rebinds Ψ A ++ Ctx.rename A Γ) σ'
          { T with ρ := T.ρ.set x (.val v), code := kc } := by
  intro σ' hA hcells v hv
  have hkind : ∀ z j, Ψ z = some j → KindAt σ' j.kind (T.ρ z) :=
    fun z j hz => KindAt.of_allowed hA rfl (henv.kind z j hz)
  have hun : ∀ z, (Ψ z).isSome = true → z ∉ A.map Prod.fst → viewEnv σ' T.ρ z = viewEnv σ T.ρ z := by
    intro z hz hzA
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hz
    simp only [viewEnv]
    cases hr : T.ρ z with
    | val _ => rfl
    | ref ℓ =>
      have hkeep := call_keep (x := x) (site := site) hpre henv hargs hcov hj hzA hr
      have hk := henv.kind z j hj
      rw [hr] at hk
      have hjv : j.kind ≠ .val := by
        intro he; rw [he] at hk; obtain ⟨_, h⟩ := hk; cases h
      obtain ⟨ℓ', o, he, hσ⟩ := kind_ref hjv hk
      cases he
      obtain ⟨o', h1, h2⟩ := hA ℓ o hσ
      rw [hkeep] at h2
      simp only [Obj.rel] at h2
      subst h2
      simp [RVal.view, h1, hσ]
  have henv' : EnvOK Ψ Γ σ T := henv
  obtain ⟨ρn, h1, h2, hreb, hren, hev⟩ := rename_facts hcells henv' hg hkind hun
  have hxF := notin_A_of_none hg hx.1
  have hbr : Ctx.holds ρn (callBridges d A) := by
    unfold callBridges
    split
    · rename_i hgo
      apply holds_growBridges
      intro p hp
      obtain ⟨j, hj, hjv⟩ := hg.ref p hp
      rw [h2 p hp, h1 p.1 (by simp [hj])]
      have hk := henv.kind p.1 j hj
      obtain ⟨ℓ, o, hr, hσ⟩ := kind_ref hjv hk
      obtain ⟨o', h1', h2'⟩ := hA ℓ o hσ
      have hle : ((calleeFrame σ next T d args x site).permOf ℓ).le .grow = true := by
        simp only [FnDef.growOnly, Bool.and_eq_true, List.all_eq_true] at hgo
        unfold Frame.permOf
        refine Mode.max_le ?_ (Mode.max_le ?_ ?_)
        · cases ℓ with
          | act b s =>
            simp only [ownMode, calleeFrame]
            by_cases hb : b = next
            · subst hb; rw [hpre.store.fresh _ s (Nat.le_refl _)] at hσ; cases hσ
            · simp only [hb, ite_false]; rfl
          | glob _ => rfl
          | stat _ => rfl
        · cases ℓ with
          | glob _ => exact hgo.1
          | act _ _ => rfl
          | stat _ => rfl
        · apply pmode_le
          intro k m _ hm
          simp only [calleeFrame, List.getElem?_map] at hm
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hm
          exact hgo.2 q (List.mem_of_getElem? hq)
      have := Obj.rel_len (Obj.rel_mono hle h2') (Mode.le_refl _)
      simp only [viewEnv, hr, RVal.view, hσ, h1']
      exact this
    · trivial
  have hxfv : x ∉ Ctx.fv (callBridges d A ++ rebinds Ψ A ++ Ctx.rename A Γ) := by
    simp only [Ctx.fv_append, List.mem_append, not_or]
    exact ⟨⟨notin_fv_callBridges hxF hxA, notin_fv_rebinds hxF⟩, notin_fv_rename hx.2.1 hxA⟩
  have hholds : Ctx.holds ρn (callBridges d A ++ rebinds Ψ A ++ Ctx.rename A Γ) :=
    (Ctx.holds_append _ _).2 ⟨(Ctx.holds_append _ _).2 ⟨hbr, hreb⟩, hren⟩
  refine EnvOK.bind (⟨hkind, henv.root, ρn, h1, hholds⟩ : EnvOK _ _ σ' T) h1 hholds hx.1 hxfv
    (r := .val v) (i := .plain) ⟨v, rfl⟩ (fun _ h => by cases h) ?_ kc
  show (d.ret.subst _).denote (ρn.set x v) v
  rw [RType.denote_subst]
  have hσ : (fun w => (substOf d.pnames (args.map fun a => (a.rename A).atom) w).eval (ρn.set x v)) =
      paramEnv σ' d (args.map (argVal σ T.ρ)) := by
    funext w
    have := lookupD_zip_map₂ (Atom.eval (ρn.set x v)) (RVal.view σ') (fun a => (a.rename A).atom)
      (argVal σ T.ρ) (d₁ := .int 0) (d₂ := .val (.int 0)) rfl d.pnames args ?_ w
    · exact this
    · intro a ha
      obtain ⟨p, hap⟩ := hargs.mem a ha
      cases a with
      | val b =>
        obtain ⟨_, hin, _⟩ := hap
        simp only [Arg.rename, Arg.atom, argVal, RVal.view]
        rw [← hev hin]
        cases b with
        | var w =>
          simp only [Atom.rename, Atom.eval]
          have : gh A w ≠ x := by
            rcases lookupD_mem w A w with hd | hm
            · have : gh A w = w := hd
              rw [this]; intro he; subst he; simp [Atom.inDom, hx.1] at hin
            · intro he; apply hxA; rw [← he]; exact List.mem_map_of_mem (f := Prod.snd) hm
          simp [Env.set, this]
        | int _ => rfl
        | bool _ => rfl
      | ref y =>
        obtain ⟨i, hy, _⟩ := hap
        have hyx : y ≠ x := fun he => by subst he; rw [hx.1] at hy; cases hy
        simp only [Arg.rename, Arg.atom, argVal, Atom.eval, Env.set, hyx, ite_false]
        rw [h1 y (by simp [hy])]
        rfl
  rw [hσ]
  exact hv

/-! ## The noalias placement is faithful -/

theorem placeArg_ref_spec {Ψ : KCtx} {y : Var} {i : VInfo} (hy : Ψ y = some i)
    {s : Goose.Noalias.SRoot} (hs : placeArg Ψ (.ref y) = s) (hne : s ≠ .other) :
    ∃ r, i.roots = [r] ∧ r.sroot = s := by
  simp only [placeArg, hy] at hs
  split at hs
  · rename_i r hr; exact ⟨r, hr, hs⟩
  · exact absurd hs.symm hne

/-- What one argument's placement says is true of the reference it passes. -/
theorem arg_faithful {Ψ : KCtx} {Γ : Ctx} {fr : FnDef} {sb : Var → Atom} (hpre : Pre σ next T)
    (henv : EnvOK Ψ Γ σ T) {a : Arg} (hap : ∃ p, ArgOK Ψ Γ fr sb a p) :
    ((argVal σ T.ρ a).toView.root).live T.act ∧
    (∀ v, placeArg Ψ a = .local v → (argVal σ T.ρ a).toView.root = .act T.act v) ∧
    (∀ k, placeArg Ψ a = .param k →
      k < T.pvals.length ∧ (argVal σ T.ρ a).toView.root = ((T.pvals.map RVal.toView).getD k ⟨.stat 0, 0, 0⟩).root) ∧
    (∀ g, placeArg Ψ a = .glob g → (argVal σ T.ρ a).toView.root = .glob g) ∧
    (placeArg Ψ a = .static → ∃ s, (argVal σ T.ρ a).toView.root = .stat s) := by
  obtain ⟨p, hap⟩ := hap
  cases a with
  | val b =>
    exact ⟨trivial, ⟨fun v h => by simp [placeArg] at h, ⟨fun k h => by simp [placeArg] at h,
      ⟨fun g h => by simp [placeArg] at h, fun _ => ⟨0, rfl⟩⟩⟩⟩⟩
  | ref y =>
    obtain ⟨i, hy, hki, hkv, _, _⟩ := hap
    obtain ⟨ℓ, _, hρy, _⟩ := kind_ref (hki ▸ hkv) (henv.kind y i hy)
    have hroot : ∀ s, placeArg Ψ (.ref y) = s → s ≠ .other → ∃ r, r.sroot = s ∧ RootAt T ℓ r := by
      intro s hs hne
      obtain ⟨r, hr, hrs⟩ := placeArg_ref_spec hy hs hne
      obtain ⟨r₀, hr₀, hat⟩ := henv.root y i ℓ hy hρy
      rw [hr, List.mem_singleton] at hr₀
      subst hr₀
      exact ⟨r₀, hrs, hat⟩
    obtain ⟨r₀, _, hat₀⟩ := henv.root y i ℓ hy hρy
    have hview : (argVal σ T.ρ (.ref y)).toView.root = ℓ := by simp [argVal, hρy, RVal.toView]
    rw [hview]
    refine ⟨RootAt.live hpre.wf hat₀, ⟨fun v hv => ?_, ⟨fun k hk => ?_, ⟨fun g hg => ?_, fun hs => ?_⟩⟩⟩⟩
    · obtain ⟨r, hrs, hat⟩ := hroot _ hv nofun
      cases r <;> simp only [Root.sroot, Goose.Noalias.SRoot.local.injEq, reduceCtorEq] at hrs
      subst hrs; exact hat
    · obtain ⟨r, hrs, hat⟩ := hroot _ hk nofun
      cases r <;> simp only [Root.sroot, Goose.Noalias.SRoot.param.injEq, reduceCtorEq] at hrs
      subst hrs
      refine ⟨(List.getElem?_eq_some_iff.mp hat).1, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hat]; rfl
    · obtain ⟨r, hrs, hat⟩ := hroot _ hg nofun
      cases r <;> simp only [Root.sroot, Goose.Noalias.SRoot.glob.injEq, reduceCtorEq] at hrs
      subst hrs; exact hat
    · obtain ⟨r, hrs, _⟩ := hroot _ hs nofun
      cases r <;> simp only [Root.sroot, reduceCtorEq] at hrs

/-- **Faithfulness.** At a call typed by the call rule, the compiler's
placement of the arguments (`site`, which the rule checks is the one the
roots give) is faithful to what the call passes: the premise
`Goose.Noalias.Faithful` of the noalias theorems is a theorem of the store
semantics. -/
theorem call_faithful {Ψ : KCtx} {Γ : Ctx} {d : FnDef} {args : List Arg}
    {site : List Goose.Noalias.SRoot} {sb : Var → Atom} (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T)
    (hargs : ArgsOK Ψ Γ T.fn sb args d.params) (hsite : site = args.map (placeArg Ψ)) :
    Goose.Noalias.Faithful T.nf site ((args.map (argVal σ T.ρ)).map RVal.toView) := by
  subst hsite
  have hget : ∀ i (hi : i < args.length),
      (((args.map (argVal σ T.ρ)).map RVal.toView).getD i ⟨.stat 0, 0, 0⟩ =
        (argVal σ T.ρ (args[i]'hi)).toView) ∧
      ((args.map (placeArg Ψ)).getD i .other = placeArg Ψ (args[i]'hi)) := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  have hout : ∀ i, args.length ≤ i → (args.map (placeArg Ψ)).getD i .other = .other := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]
  have hfa := fun i (h : i < args.length) =>
    arg_faithful (fr := T.fn) (sb := sb) hpre henv (hargs.mem (args[i]'h) (List.getElem_mem h))
  have hsplit : ∀ i, (args.map (placeArg Ψ)).getD i .other ≠ .other → i < args.length := by
    intro i hne
    rcases Nat.lt_or_ge i args.length with h | h
    · exact h
    · exact absurd (hout i h) hne
  refine ⟨by simp, fun i hi => ?_, fun i v hv => ?_, fun i k hk => ?_, fun i g hg => ?_, fun i hs => ?_⟩
  · have hi' : i < args.length := by simpa using hi
    rw [(hget i hi').1]; exact (hfa i hi').1
  · have hi := hsplit i (by rw [hv]; nofun)
    rw [(hget i hi).1]; rw [(hget i hi).2] at hv; exact (hfa i hi).2.1 v hv
  · have hi := hsplit i (by rw [hk]; nofun)
    rw [(hget i hi).1]; rw [(hget i hi).2] at hk
    obtain ⟨h1, h2⟩ := (hfa i hi).2.2.1 k hk
    exact ⟨by simpa [Frame.nf] using h1, h2⟩
  · have hi := hsplit i (by rw [hg]; nofun)
    rw [(hget i hi).1]; rw [(hget i hi).2] at hg; exact (hfa i hi).2.2.2.1 g hg
  · have hi := hsplit i (by rw [hs]; nofun)
    rw [(hget i hi).1]; rw [(hget i hi).2] at hs; exact (hfa i hi).2.2.2.2 hs

/-- **The call step.** -/
theorem step_call {Ψ : KCtx} {Γ : Ctx} {x : Var} {f : FName} {args : List Arg}
    {site : List Goose.Noalias.SRoot} {d : FnDef} {A : List (Var × Var)} (hP : ProgOK Δ₀ P)
    (hpre : Pre σ next T) (henv : EnvOK Ψ Γ σ T) (hd : P f = some d)
    (hargs : ArgsOK Ψ Γ T.fn (substOf d.pnames (args.map Arg.atom)) args d.params)
    (hgm : d.gmode.le T.fn.gmode = true) (hx : Fresh Ψ Γ T.fn x) (hxA : x ∉ A.map Prod.snd)
    (hcov : Covers Ψ A (fun i => i.kind ≠ .val ∧ mayWrite Ψ d args i))
    (hg : GhostsOK Ψ Γ T.fn.pnames A) (hsite : site = args.map (placeArg Ψ)) :
    StepRes Δ₀ P σ next T kc rest (Ψ.set x .plain)
      (.bind x (d.ret.subst (substOf d.pnames (args.map fun a => (a.rename A).atom))) ::
        callBridges d A ++ rebinds Ψ A ++ Ctx.rename A Γ)
      (stepStmt P pe true σ next T (.call x f args site) kc rest) := by
  have hfn : FnOK Δ₀ P d := hP f d hd
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  have hargval : ∀ a ∈ args, a.atom.eval ρw = (argVal σ T.ρ a).view σ := by
    intro a ha
    obtain ⟨p, hap⟩ := hargs.mem a ha
    cases a with
    | val b => exact Atom.eval_scope hag hap.2.1
    | ref y => obtain ⟨i, hy, _⟩ := hap; exact hag y (by simp [hy])
  have hσ := substOf_paramEnv (d := d) (ρw := ρw) (σ := σ) (ρ₀ := T.ρ) rfl hargval
  have hlen : (args.map (argVal σ T.ρ)).length = d.params.length := by simp [hargs.length]
  have hentry : Ctx.holds (paramEnv σ d (args.map (argVal σ T.ρ))) d.sigCtx := by
    refine ArgsOK.holds hρw hσ ?_ hargs ?_
    · intro y i hy hk
      rw [hag y (by simp [hy])]
      exact KindAt.hasTy hpre.store.cells hk (henv.kind y i hy)
    · intro z a hm
      rw [← hσ]
      show (lookupD (Atom.int 0) (d.pnames.zip (args.map Arg.atom)) z).eval ρw = a.atom.eval ρw
      rw [lookupD_zip_nodup (Atom.int 0) hfn.nodup (by
        rw [List.zip_map_right]
        exact List.mem_map_of_mem (f := Prod.map id Arg.atom) hm)]
  have hkinds : (d.params.zip (args.map (argVal σ T.ρ))).all (fun q => kindOK σ q.1.kind q.2) = true :=
    ArgsOK.kinds (fun y i hy => henv.kind y i hy) hargs
  simp only [stepStmt, hd, hlen, hkinds, and_self, ite_true, hentry, decide_true, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ite_false]
  exact .call (call_top hP hpre henv hd hargs hentry) rfl rfl (call_perm hpre henv hargs hgm)
    hx.2.2 (call_post hpre henv hargs hx hxA hcov hg)
    (fun hT => Goose.Noalias.Reach.call hT (call_faithful hpre henv hargs hsite) hpre.act
      (fun _ h => h))

end Goose.Ref
