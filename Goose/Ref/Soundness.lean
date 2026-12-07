import Goose.Ref.Call

/-!
# λG with a store: type soundness

**Progress and preservation** (`step_ok`): a well-typed configuration
(`ConfOK`) does not go wrong in one step of the checked semantics, and if
it steps, the next configuration is well typed. The checked semantics
tests every annotation, so "does not go wrong" includes: no index or `pop`
out of bounds, no value or reference of the wrong kind, no signed overflow
and no failed ascription in a λG expression, no loop invariant false at a
loop's head, no callee entered outside its parameter refinements and no
result outside its result refinement.

**Soundness** (`run_ok`, `soundness_ref`): from a well-typed initial
configuration, no run of any length goes wrong. Programs here may loop
and recurse, so a run need not end; soundness is the statement about every
prefix.
-/

namespace Goose.Ref

open Goose.Core

variable {Δ₀ : Sigs} {P : Prog} {pe : PureEnv}

/-- **One statement**, by induction on its typing derivation. -/
theorem stmt_step (hP : ProgOK Δ₀ P) (hφ : FSat pe.φc Δ₀) {T : Frame} {Ψ Ψ' : KCtx} {Γ Γ' : Ctx}
    {s : Stmt} (h : STy Δ₀ P T.fn Ψ Γ s Ψ' Γ') :
    ∀ {σ : Store} {next : Nat} {kc : List Stmt} {rest : List Frame}, Pre σ next T → EnvOK Ψ Γ σ T →
      StepRes Δ₀ P σ next T kc rest Ψ' Γ' (stepStmt P pe true σ next T s kc rest) := by
  induction h with
  | skip => exact fun hpre henv => step_skip hpre henv
  | seq h1 h2 _ _ => exact fun hpre henv => step_seq hpre henv h1 h2
  | conseq hle1 _ hle2 ih => exact fun hpre henv => (ih hpre (henv.of_le hle1)).weaken hle2
  | let_ hx he _ hxT hfv => exact fun hpre henv => step_let hφ hpre henv hx he hxT hfv
  | varCell hx hsl _ ha hin => exact fun hpre henv => step_varCell hpre henv hx hsl ha hin
  | varArr hx hsl => exact fun hpre henv => step_varArr hpre henv hx hsl
  | glob hx => exact fun hpre henv => step_glob hpre henv hx
  | bindRef hx hy hk => exact fun hpre henv => step_bindRef hpre henv hx hy hk
  | rebind hx hy hk hxp hg => exact fun hpre henv => step_rebind hpre henv hx hy hk hxp hg
  | assign hx hperm ha hin _ hcov hg =>
    exact fun hpre henv => step_assign hpre henv hx hperm ha hin hcov hg
  | store hx hperm hi hBi hiin ha hain hb =>
    exact fun hpre henv => step_store hpre henv hx hperm hi hBi hiin ha hain hb
  | push hx hperm ha hin hxA hcov hg =>
    exact fun hpre henv => step_push hpre henv hx hperm ha hin hxA hcov hg
  | pop hx hperm hne hy hyA hxA hcov hg =>
    exact fun hpre henv => step_pop hpre henv hx hperm hne hy hyA hxA hcov hg
  | ite hc hin h1 h2 _ _ => exact fun hpre henv => step_ite hpre henv hc hin h1 h2
  | loop ht he hT htT hfv hIfv hbody _ =>
    exact fun hpre henv => step_loop hφ hpre henv ht he hT htT hfv hIfv hbody
  | call hd hargs hgm hx hxA hcov hg hsite =>
    exact fun hpre henv => step_call hP hpre henv hd hargs hgm hx hxA hcov hg hsite

/-! ## The stack -/

/-- How the store changed, from the point of view of activation `C`: every
location stays, and what existed when `C` began changed within `C`'s
permission. -/
def Upd (C : Frame) (σ σ' : Store) : Prop :=
  ∀ ℓ o, σ ℓ = some o → ∃ o', σ' ℓ = some o' ∧ ((C.entry ℓ).isSome = true → Obj.rel (C.permOf ℓ) o o')

theorem chain_upd {σ σ' : Store} : ∀ {C : Frame} {rest : List Frame}, ChainOK Δ₀ P σ C rest →
    Upd C σ σ' → ChainOK Δ₀ P σ' C rest
  | _, [], _, _ => trivial
  | C, F :: rest, ⟨hA, hpost, hle, hact, hdom, hwf, hch⟩, hu => by
    refine ⟨fun ℓ o he => ?_, hpost, hle, hact, hdom, hwf, chain_upd hch (fun ℓ o hσ => ?_)⟩
    · obtain ⟨o₁, h1, h2⟩ := hA ℓ o he
      obtain ⟨o₂, h3, h4⟩ := hu ℓ o₁ h1
      exact ⟨o₂, h3, Obj.rel_trans h2 (h4 (by simp [he]))⟩
    · obtain ⟨o', h1, h2⟩ := hu ℓ o hσ
      exact ⟨o', h1, fun hF => Obj.rel_mono (hle ℓ (hdom ℓ hF)) (h2 (hdom ℓ hF))⟩

/-- `ChainOK` reads an activation's number, function, parameters, entry
store and destination, not its variables or code. -/
theorem chainOK_frame {σ : Store} {C C' : Frame} {rest : List Frame} (hact : C'.act = C.act)
    (hfn : C'.fn = C.fn) (hpv : C'.pvals = C.pvals) (hent : C'.entry = C.entry)
    (hdest : C'.dest = C.dest) (h : ChainOK Δ₀ P σ C rest) : ChainOK Δ₀ P σ C' rest := by
  have hperm : C'.permOf = C.permOf := by
    funext ℓ; simp only [Frame.permOf, hact, hfn, hpv]
  cases rest with
  | nil => trivial
  | cons F rest =>
    obtain ⟨hA, hpost, hle, hlt, hdom, hwf, hch⟩ := h
    refine ⟨?_, ?_, ?_, hact ▸ hlt, hent ▸ hdom, hwf, hch⟩
    · intro ℓ o he; rw [hent] at he; rw [hperm]; exact hA ℓ o he
    · intro σ' hA' hc v hv
      rw [hdest]
      refine hpost σ' (fun ℓ o he => ?_) hc v (by rw [← hfn, ← hpv]; exact hv)
      rw [← hent] at he; rw [← hperm]; exact hA' ℓ o he
    · intro ℓ he; rw [hent] at he; rw [hperm]; exact hle ℓ he

theorem upd_of_changed {T : Frame} {σ σ' : Store} (hwf : FrameWF T) (h : Changed T σ σ') :
    Upd T σ σ' := by
  intro ℓ o hσ
  obtain ⟨o', h1, h2⟩ := h ℓ o hσ
  refine ⟨o', h1, fun he => h2 (fun s hs => ?_)⟩
  subst hs
  rw [hwf.entry _ s (Nat.le_refl _)] at he
  cases he

/-! ## Returning -/

/-- A finished body's result is in its refinement, in its parameter
environment. -/
theorem ret_ok {σ : Store} {T : Frame} {Ψ : KCtx} {Γ : Ctx} (hfn : FnOK Δ₀ P T.fn) (hwf : FrameWF T)
    (henv : EnvOK Ψ Γ σ T) (hret : RetOK T.fn Ψ Γ) :
    T.fn.ret.denote (paramEnv σ T.fn T.pvals) (T.fn.res.eval (viewEnv σ T.ρ)) := by
  obtain ⟨_, hfv, hres, hsem⟩ := hret
  obtain ⟨ρw, hag, hρw⟩ := henv.holds
  have h1 := hsem ρw hρw
  rw [Atom.eval_scope hag hres] at h1
  refine (RType.denote_congr T.fn.ret (fun y hy => ?_)).1 h1
  rw [hag y (hfv y hy)]
  -- a variable the result refinement mentions is a parameter
  have hy' := hfn.ret_fv y hy
  obtain ⟨k, hk, he⟩ := List.getElem_of_mem hy'
  have hk' : k < T.pvals.length := by rw [hwf.plen]; simpa [FnDef.pnames] using hk
  have hpn : T.fn.pnames[k]? = some y := by rw [List.getElem?_eq_getElem hk, he]
  have hpv : T.pvals[k]? = some T.pvals[k] := List.getElem?_eq_getElem hk'
  simp only [viewEnv, paramEnv, bindR]
  rw [hwf.params k y _ hpn hpv, lookupD_zip_nodup _ hfn.nodup (Ref.mem_zip_of_getElem? hpn hpv)]

/-! ## Progress and preservation -/

/-- **Progress and preservation.** A well-typed configuration does not go
wrong in one step of the checked semantics, and steps to a well-typed
configuration. -/
theorem step_ok (hP : ProgOK Δ₀ P) (hφ : FSat pe.φc Δ₀) {c : Config} (hc : ConfOK Δ₀ P c) :
    match step P pe true c with
    | .next c' => ConfOK Δ₀ P c'
    | .done _ => True
    | .abort => True
    | .wrong => False := by
  obtain ⟨σ, next, stack⟩ := c
  obtain ⟨hst, hstack⟩ := hc
  dsimp only at hst hstack
  cases stack with
  | nil => exact hstack.elim
  | cons T rest =>
    obtain ⟨⟨hfn, hwf, Ψ, Γ, henv, hcode⟩, hact, hdom, hch, hreach⟩ := hstack
    simp only [step, stepTop]
    cases hcd : T.code with
    | nil =>
      rw [hcd] at hcode
      cases hcode with
      | nil hret =>
        have hr := ret_ok hfn hwf henv hret
        simp only [stepRet, hr, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ite_false]
        cases rest with
        | nil => trivial
        | cons F rest' =>
          obtain ⟨hA, hpost, _, hlt, hdom', hwfF, hch'⟩ := hch
          refine ⟨hst, hpost σ hA hst.cells _ hr, Nat.lt_trans hlt hact, ?_, ?_, ?_⟩
          · intro G hG ℓ hℓ
            rcases List.mem_cons.mp hG with hG | hG
            · subst hG; exact hdom F (by simp) ℓ hℓ
            · exact hdom G (by simp [hG]) ℓ hℓ
          · exact chainOK_frame (C := F) (C' := { F with ρ := F.ρ.set T.dest _ }) rfl rfl rfl rfl rfl hch'
          · intro G hG
            rcases List.mem_cons.mp hG with hG | hG
            · subst hG; exact hreach F (by simp)
            · exact hreach G (by simp [hG])
    | cons s kc =>
      dsimp only
      rw [hcd] at hcode
      cases hcode with
      | cons hs hk =>
        have hpre : Pre σ next T := ⟨hst, hwf, hact⟩
        have hres := stmt_step (pe := pe) (rest := rest) (kc := kc) hP hφ hs hpre henv
        revert hres
        generalize stepStmt P pe true σ next T s kc rest = o
        intro hres
        cases hres with
        | abort => trivial
        | plain hst' hch' hpn henv' hseq =>
          rename_i σ' ρ' pre Ψ₁ Γ₁
          refine ⟨hst', ⟨hfn, ⟨fun k p r hp hr => ?_, hwf.plen, hwf.older, hwf.entry⟩, Ψ₁, Γ₁, henv',
            CodeOK.append hseq hk⟩, hact, ?_, ?_, ?_⟩
          · show ρ' p = r
            rw [hpn p (List.mem_of_getElem? hp)]
            exact hwf.params k p r hp hr
          · intro G hG ℓ hℓ
            have hold : (σ ℓ).isSome = true := by
              rcases List.mem_cons.mp hG with hG | hG
              · subst hG; exact hdom T (by simp) ℓ hℓ
              · exact hdom G (by simp [hG]) ℓ hℓ
            obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hold
            obtain ⟨o', h1, _⟩ := hch' ℓ o ho
            simp [h1]
          · exact chainOK_frame (C := T) (C' := { T with ρ := ρ', code := pre ++ kc }) rfl rfl rfl
              rfl rfl (chain_upd hch (upd_of_changed hwf hch'))
          · intro G hG
            rcases List.mem_cons.mp hG with hG | hG
            · subst hG; exact hreach T (by simp)
            · exact hreach G (by simp [hG])
        | call htop hCact hCent hperm hdest hpost hreachC =>
          rename_i C
          refine ⟨⟨hst.cells, fun m s' hm => hst.fresh m s' (by dsimp only at hm; omega), hst.globs⟩,
            htop, by dsimp only; omega, ?_, ?_, ?_⟩
          · intro G hG ℓ hℓ
            rcases List.mem_cons.mp hG with hG | hG
            · subst hG; rw [hCent] at hℓ; exact hℓ
            · rcases List.mem_cons.mp hG with hG | hG
              · subst hG; exact hdom T (by simp) ℓ hℓ
              · exact hdom G (by simp [hG]) ℓ hℓ
          · refine ⟨fun ℓ o he => ⟨o, by rw [hCent] at he; exact he, Obj.rel_refl _ _⟩, ?_, ?_,
              by rw [hCact]; exact hact, fun ℓ hℓ => by rw [hCent]; exact hdom T (by simp) ℓ hℓ,
              ⟨hwf.params, hwf.plen, hwf.older, hwf.entry⟩,
              chainOK_frame (C := T) (C' := { T with code := kc }) rfl rfl rfl rfl rfl hch⟩
            · intro σ' hA hc v hv
              refine ⟨hfn, ⟨fun k p r hp hr => ?_, hwf.plen, hwf.older, hwf.entry⟩, _, _,
                hpost σ' hA hc v hv, hk⟩
              show T.ρ.set C.dest (.val v) p = r
              have hp' : T.fn.pnames[k]? = some p := hp
              rw [REnv.set_other _ _ (fun he => hdest (by rw [← he]; exact List.mem_of_getElem? hp'))]
              exact hwf.params k p r hp hr
            · intro ℓ hℓ; rw [hCent] at hℓ; exact hperm ℓ hℓ
          · intro G hG
            rcases List.mem_cons.mp hG with hG | hG
            · subst hG; exact hreachC (hreach T (by simp))
            · rcases List.mem_cons.mp hG with hG | hG
              · subst hG; exact hreach T (by simp)
              · exact hreach G (by simp [hG])

/-! ## Runs -/

/-- **Soundness for runs.** From a well-typed configuration, no run of any
length goes wrong, and a run that has not ended is in a well-typed
configuration. -/
theorem run_ok (hP : ProgOK Δ₀ P) (hφ : FSat pe.φc Δ₀) :
    ∀ (n : Nat) {c : Config}, ConfOK Δ₀ P c →
      run P pe true n c ≠ .wrong ∧ ∀ c', run P pe true n c = .next c' → ConfOK Δ₀ P c'
  | 0, c, hc => ⟨nofun, fun c' h => by cases h; exact hc⟩
  | n + 1, c, hc => by
    have hs := step_ok (pe := pe) hP hφ hc
    simp only [run]
    revert hs
    cases step P pe true c with
    | next c' => intro hs; exact run_ok hP hφ n hs
    | done v => intro _; exact ⟨nofun, fun _ h => by cases h⟩
    | abort => intro _; exact ⟨nofun, fun _ h => by cases h⟩
    | wrong => intro hs; exact hs.elim

/-- A program's `main`: no parameters, a well-typed body. -/
structure MainOK (Δ₀ : Sigs) (P : Prog) (main : FnDef) : Prop where
  fn : FnOK Δ₀ P main
  noparams : main.params = []

/-- The initial configuration is well typed. -/
theorem init_ok {main : FnDef} (hm : MainOK Δ₀ P main) (G : Nat → List Int) :
    ConfOK Δ₀ P (Config.init main G) := by
  have hcode := hm.fn.body
  rw [hm.noparams] at hcode
  refine ⟨⟨fun ℓ B v h => ?_, fun m s _ => rfl, fun g => ⟨G g, rfl⟩⟩, ⟨hm.fn, ⟨fun k p r hp _ => ?_,
    by simp [hm.noparams], fun k ℓ h => by simp at h, fun m s _ => rfl⟩,
    initK [] 0, [], ⟨fun z i h => by simp [initK] at h, fun z i ℓ h => by simp [initK] at h,
    viewEnv (initStore G) (fun _ => .val (.int 0)), fun _ _ => rfl, trivial⟩, ?_⟩, Nat.zero_lt_one,
    fun F hF ℓ hℓ => ?_, trivial, fun F hF => ?_⟩
  · cases ℓ <;> simp [Config.init, initStore] at h
  · simp [FnDef.pnames, hm.noparams] at hp
  · simpa [Config.init, FnDef.sigCtx, hm.noparams] using hcode
  · simp only [List.mem_singleton] at hF
    subst hF; exact hℓ
  · simp only [List.mem_singleton] at hF
    subst hF; exact Goose.Noalias.Reach.main 0

/-- **Type soundness of λG with a store.** A well-typed program, started
from its `main` with any global arrays, never goes wrong in the checked
semantics, however long it runs. -/
theorem soundness_ref {main : FnDef} (hP : ProgOK Δ₀ P) (hm : MainOK Δ₀ P main)
    (hφ : FSat pe.φc Δ₀) (G : Nat → List Int) (n : Nat) :
    run P pe true n (Config.init main G) ≠ .wrong :=
  (run_ok hP hφ n (init_ok hm G)).1

/-- With λG's own pure program for the expressions: the λG theorems supply
the hypothesis on pure functions (`progEnv_sat`). -/
theorem soundness_ref_prog {P₀ : Goose.Core.Program} (hP₀ : Goose.Core.ProgOK P₀) {P : Prog} {main : FnDef}
    (hP : Goose.Ref.ProgOK (progSigs P₀) P) (hm : MainOK (progSigs P₀) P main) (G : Nat → List Int)
    (n : Nat) :
    run P ⟨progEnv P₀, uprogEnv P₀.erase⟩ true n (Config.init main G) ≠ .wrong :=
  soundness_ref hP hm (progEnv_sat hP₀) G n

end Goose.Ref
