import Goose.Ref.Soundness

/-!
# λG with a store: erasure

The unchecked semantics (`chk = false`) is the erased program: it tests no
annotation (no loop invariant, no parameter or result refinement), and its
λG expressions are the erased ones (`Expr.erase`, `UExpr.eval`), the
release build in which signed arithmetic wraps. It keeps the casts and the
run-time traps (bounds, `pop` on an empty array, kinds).

* `step_erase`: with no typing assumption, wherever the checked step does
  not go wrong, the unchecked step has the same outcome. Annotations can
  make a program fail a check, never change what it computes. This is
  λG's `eval_erase_of_eval`, step by step.
* `erasure_ref`: for a well-typed configuration, the checked and the
  erased runs agree at every length: no check erasure removes could have
  failed, and no signed operation overflows (`release_eq_debug_ref`).
* `erased_soundness_ref`: so the erased program, the one that is compiled,
  does not go wrong.
-/

namespace Goose.Ref

open Goose.Core

variable {Δ₀ : Sigs} {P : Prog} {pe : PureEnv}

theorem evalPure_erase (hr : pe.φc.Refines pe.φe) {e : Expr} {ρ : Env}
    (h : evalPure pe true e ρ ≠ .wrong) : evalPure pe false e ρ = evalPure pe true e ρ := by
  simp only [evalPure, ite_true, Bool.false_eq_true, ite_false] at h ⊢
  exact eval_erase_of_eval hr e ρ h

theorem stepRet_erase {σ : Store} {next : Nat} {T : Frame} {rest : List Frame}
    (h : stepRet true σ next T rest ≠ .wrong) : stepRet false σ next T rest = stepRet true σ next T rest := by
  unfold stepRet at h ⊢
  by_cases hret : T.fn.ret.denote (paramEnv σ T.fn T.pvals) (T.fn.res.eval (viewEnv σ T.ρ))
  · simp only [hret, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  · simp only [hret, decide_false, Bool.not_false, Bool.and_self, ite_true] at h
    exact (h rfl).elim

theorem stepStmt_erase (hr : pe.φc.Refines pe.φe) {σ : Store} {next : Nat} {T : Frame}
    {s : Stmt} {k : List Stmt} {rest : List Frame} (h : stepStmt P pe true σ next T s k rest ≠ .wrong) :
    stepStmt P pe false σ next T s k rest = stepStmt P pe true σ next T s k rest := by
  cases s with
  | let_ x e =>
    simp only [stepStmt] at h ⊢
    rw [evalPure_erase hr (fun he => h (by rw [he]))]
  | loop t e I body =>
    simp only [stepStmt] at h ⊢
    by_cases hI : Ctx.holds (viewEnv σ T.ρ) I
    · simp only [hI, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false] at h ⊢
      rw [evalPure_erase hr (fun he => h (by rw [he]))]
    · simp only [hI, decide_false, Bool.not_false, Bool.and_self, ite_true] at h
      exact (h rfl).elim
  | call x f args site =>
    simp only [stepStmt] at h ⊢
    cases hd : P f with
    | none => rfl
    | some d =>
      rw [hd] at h
      simp only at h ⊢
      split
      · rename_i hok
        simp only [hok, and_self, ite_true] at h
        by_cases hent : Ctx.holds (paramEnv σ d (args.map (argVal σ T.ρ))) d.sigCtx
        · simp only [hent, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
        · simp only [hent, decide_false, Bool.not_false, Bool.and_self, ite_true] at h
          exact (h rfl).elim
      · rfl
  | _ => rfl

/-- **Erasure, one step.** With no typing assumption, wherever the checked
step does not go wrong, the erased step has the same outcome. -/
theorem step_erase (hr : pe.φc.Refines pe.φe) {c : Config} (h : step P pe true c ≠ .wrong) :
    step P pe false c = step P pe true c := by
  obtain ⟨σ, next, stack⟩ := c
  cases stack with
  | nil => rfl
  | cons T rest =>
    simp only [step, stepTop] at h ⊢
    cases hc : T.code with
    | nil => rw [hc] at h; exact stepRet_erase h
    | cons s k => rw [hc] at h; exact stepStmt_erase hr h

/-- **Erasure.** From a well-typed configuration, the erased program's run
is the checked program's, at every length. -/
theorem erasure_ref (hP : ProgOK Δ₀ P) (hφ : FSat pe.φc Δ₀) (hr : pe.φc.Refines pe.φe) :
    ∀ (n : Nat) {c : Config}, ConfOK Δ₀ P c → run P pe false n c = run P pe true n c
  | 0, _, _ => rfl
  | n + 1, c, hc => by
    have hs := step_ok (pe := pe) hP hφ hc
    have hne : step P pe true c ≠ .wrong := by
      intro he; rw [he] at hs; exact hs
    simp only [run]
    rw [step_erase hr hne]
    revert hs
    cases step P pe true c with
    | next c' => intro hs; exact erasure_ref hP hφ hr n hs
    | done _ => intro _; rfl
    | abort => intro _; rfl
    | wrong => intro hs; exact hs.elim

/-- **No signed overflow, with a store.** `erasure_ref` read for overflow:
the release build (signed arithmetic wraps) and the debug build (signed
overflow goes wrong) never differ in a well-typed program. -/
theorem release_eq_debug_ref (hP : ProgOK Δ₀ P) (hφ : FSat pe.φc Δ₀) (hr : pe.φc.Refines pe.φe)
    (n : Nat) {c : Config} (hc : ConfOK Δ₀ P c) : run P pe false n c = run P pe true n c :=
  erasure_ref hP hφ hr n hc

/-- **Soundness of the erased program**: a well-typed program, compiled
with its checks erased, never goes wrong. -/
theorem erased_soundness_ref {main : FnDef} (hP : ProgOK Δ₀ P) (hm : MainOK Δ₀ P main)
    (hφ : FSat pe.φc Δ₀) (hr : pe.φc.Refines pe.φe) (G : Nat → List Int) (n : Nat) :
    run P pe false n (Config.init main G) ≠ .wrong := by
  rw [erasure_ref hP hφ hr n (init_ok hm G)]
  exact soundness_ref hP hm hφ G n

/-- The same, with λG's own pure program for the expressions. -/
theorem erased_soundness_ref_prog {P₀ : Goose.Core.Program} (hP₀ : Goose.Core.ProgOK P₀) {P : Prog}
    {main : FnDef} (hP : Goose.Ref.ProgOK (progSigs P₀) P) (hm : MainOK (progSigs P₀) P main)
    (G : Nat → List Int) (n : Nat) :
    run P ⟨progEnv P₀, uprogEnv P₀.erase⟩ false n (Config.init main G) ≠ .wrong :=
  erased_soundness_ref hP hm (progEnv_sat hP₀) (progEnv_refines P₀) G n

end Goose.Ref
