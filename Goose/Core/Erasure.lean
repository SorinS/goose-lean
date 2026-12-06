import Goose.Core.Soundness

/-!
# λG: erasure

Refinements are erased: the compiled program carries no refinement and
checks none (goose-spring's spring.md §8). This file defines the erased language, the
erasure of annotated programs, and proves:

* `eval_erase_of_eval`: with no typing assumption, erasure never changes a
  result. Where the checked program returns a value, the erased program
  returns the same value. Annotations can only make the checked program
  fail, never change what it computes.
* `erasure`: for a well-typed program, the checked and the erased program
  agree exactly. No check that erasure removed could have failed.
* `erased_soundness`: so the erased program, the one that runs, evaluates to
  a value of the expression's refined type.

The bounds check of `a[i]` is not an annotation: it is a run-time trap, like
division by zero, and the erased language keeps it (`Val.index` is shared by
both evaluators). What the refinement buys is `erased_soundness`: in a
well-typed program the check never fires.
-/

namespace Goose.Core

/-- Erased (target) expressions: no ascriptions. -/
inductive UExpr where
  | atom (a : Atom)
  | binop (op : BinOp) (a b : Atom)
  | let_ (x : Var) (e₁ e₂ : UExpr)
  | ite (c : Atom) (e₁ e₂ : UExpr)
  | guard (c : Atom) (eElse rest : UExpr)
  | call (f : FName) (args : List Atom)
  | len (a : Atom)
  | index (a i : Atom)
  deriving Repr

/-- Erased function definitions: parameter names only, no refinements. -/
structure UFnDef where
  params : List Var
  body : UExpr
  deriving Repr

abbrev UProgram := List (FName × UFnDef)

/-- Evaluation of erased expressions. No annotation is checked. -/
def UExpr.eval (φ : FEnv) (ρ : Env) : UExpr → Option Val
  | .atom a => some (a.eval ρ)
  | .binop op a b => op.eval (a.eval ρ) (b.eval ρ)
  | .let_ x e₁ e₂ =>
    match e₁.eval φ ρ with
    | some v => e₂.eval φ (ρ.set x v)
    | none => none
  | .ite c e₁ e₂ =>
    match c.eval ρ with
    | .bool true => e₁.eval φ ρ
    | .bool false => e₂.eval φ ρ
    | _ => none
  | .guard c eElse rest =>
    match c.eval ρ with
    | .bool true => rest.eval φ ρ
    | .bool false => eElse.eval φ ρ
    | _ => none
  | .call f args => φ.call f (args.map (Atom.eval ρ))
  | .len a => (a.eval ρ).length?
  | .index a i => (a.eval ρ).index (i.eval ρ)

/-- An erased function checks only its arity. -/
def UFnDef.run (φ : FEnv) (d : UFnDef) (vs : List Val) : Option Val :=
  if vs.length = d.params.length then d.body.eval φ (bindArgs d.params vs) else none

def uprogEnv : UProgram → FEnv
  | [] => fun _ => none
  | (f, d) :: P => (uprogEnv P).set f (d.run (uprogEnv P))

/-! ## Erasure -/

def Expr.erase : Expr → UExpr
  | .atom a => .atom a
  | .binop op a b => .binop op a b
  | .let_ x e₁ e₂ => .let_ x e₁.erase e₂.erase
  | .ite c e₁ e₂ => .ite c e₁.erase e₂.erase
  | .guard c eElse rest => .guard c eElse.erase rest.erase
  | .ann e _ => e.erase
  | .call f args => .call f args
  | .len a => .len a
  | .index a i => .index a i

def FnDef.erase (d : FnDef) : UFnDef := ⟨d.params.map Prod.fst, d.body.erase⟩

def Program.erase (P : Program) : UProgram := P.map fun fd => (fd.1, fd.2.erase)

/-- `φc` refines to `φe`: whenever a call returns in `φc`, it returns the
same value in `φe`. -/
def FEnv.Refines (φc φe : FEnv) : Prop :=
  ∀ f vs v, φc.call f vs = some v → φe.call f vs = some v

/-- Erasure keeps every result, with no typing assumption. -/
theorem eval_erase_of_eval {φc φe : FEnv} (hr : φc.Refines φe) :
    ∀ (e : Expr) (ρ : Env) (v : Val), e.eval φc ρ = some v → e.erase.eval φe ρ = some v
  | .atom _, _, _, h => h
  | .binop _ _ _, _, _, h => h
  | .let_ x e₁ e₂, ρ, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i v₁ h₁
      simp only [Expr.erase, UExpr.eval, eval_erase_of_eval hr e₁ ρ v₁ h₁]
      exact eval_erase_of_eval hr e₂ _ v h
    · cases h
  | .ite c e₁ e₂, ρ, v, h => by
    simp only [Expr.eval] at h
    simp only [Expr.erase, UExpr.eval]
    split at h
    · rename_i hc; rw [hc]; exact eval_erase_of_eval hr e₁ ρ v h
    · rename_i hc; rw [hc]; exact eval_erase_of_eval hr e₂ ρ v h
    · cases h
  | .guard c eElse rest, ρ, v, h => by
    simp only [Expr.eval] at h
    simp only [Expr.erase, UExpr.eval]
    split at h
    · rename_i hc; rw [hc]; exact eval_erase_of_eval hr rest ρ v h
    · rename_i hc; rw [hc]; exact eval_erase_of_eval hr eElse ρ v h
    · cases h
  | .ann e T, ρ, v, h => by
    simp only [Expr.eval] at h
    split at h
    · rename_i v' he
      split at h
      · cases h; exact eval_erase_of_eval hr e ρ _ he
      · cases h
    · cases h
  | .call f args, ρ, v, h => hr f _ v h
  | .len _, _, _, h => h
  | .index _ _, _, _, h => h

/-- A program's checked functions refine its erased ones. -/
theorem progEnv_refines : ∀ (P : Program), (progEnv P).Refines (uprogEnv P.erase)
  | [] => fun _ _ _ h => by simp [FEnv.call, progEnv] at h
  | (f, d) :: P => by
    have ih := progEnv_refines P
    intro g vs v h
    by_cases hg : g = f
    · subst hg
      simp only [FEnv.call, progEnv, FEnv.set, ite_true, FnDef.run] at h
      simp only [Program.erase, List.map_cons, FEnv.call, uprogEnv, FEnv.set, ite_true,
        UFnDef.run, FnDef.erase, List.length_map]
      split at h
      · rename_i hpre
        split at h
        · rename_i v' hb
          split at h
          · cases h
            simp only [hpre.1, ite_true]
            exact eval_erase_of_eval ih d.body _ _ hb
          · cases h
        · cases h
      · cases h
    · simp only [FEnv.call, progEnv, FEnv.set, hg, ite_false] at h
      have := ih g vs v (by simpa [FEnv.call] using h)
      simpa [Program.erase, FEnv.call, uprogEnv, FEnv.set, hg] using this

/-- **Erasure.** For a well-typed program, evaluating the erased program
gives exactly the result of the checked one: no removed check could fail. -/
theorem erasure {P : Program} (hP : ProgOK P) {Γ : Ctx} {e : Expr} {T : RType}
    (h : HasType (progSigs P) Γ e T) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    e.erase.eval (uprogEnv P.erase) ρ = e.eval (progEnv P) ρ := by
  obtain ⟨v, hv, _⟩ := program_soundness hP h hρ
  rw [hv]
  exact eval_erase_of_eval (progEnv_refines P) e ρ v hv

/-- **Soundness of the erased program**, the one that is compiled and run. -/
theorem erased_soundness {P : Program} (hP : ProgOK P) {Γ : Ctx} {e : Expr} {T : RType}
    (h : HasType (progSigs P) Γ e T) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    ∃ v, e.erase.eval (uprogEnv P.erase) ρ = some v ∧ T.denote ρ v := by
  rw [erasure hP h hρ]
  exact program_soundness hP h hρ

end Goose.Core
