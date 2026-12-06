import Goose.Core.Soundness

/-!
# λG: erasure

Refinements are erased: the compiled program carries no refinement and
checks none (goose-spring's spring.md §8). This file defines the erased language, the
erasure of annotated programs, and proves:

* `eval_erase_of_eval`: with no typing assumption, erasure never changes an
  outcome. Where the checked program does not go wrong, the erased program
  has the same outcome: the same value, or an abort at the same cast.
  Annotations can only make the checked program fail, never change what it
  computes.
* `erasure`: for a well-typed program, the checked and the erased program
  agree exactly. No check that erasure removed could have failed.
* `erased_soundness`: so the erased program, the one that runs, does not go
  wrong: it evaluates to a value of the expression's refined type, or
  aborts at a checked cast. `erased_soundness_castFree`: with no cast, it
  evaluates to a value.

The erased program is also the *release* build of fixed-width arithmetic:
there a signed result out of range wraps, where the checked semantics (the
debug build) goes wrong. `IntTy.evalOp_unchecked` shows the two agree
wherever the checked operation does not go wrong, so `erasure` also says
that in a well-typed program no signed operation overflows, and the
release build's wrapping and the debug build's abort never differ
(`release_eq_debug` restates it under that name).

Erasure removes only proved checks: the ascriptions and the functions'
parameter and result refinements. The checked cast `a as T` is not proved,
so it stays, and an abort at a cast is an outcome of both languages. The
bounds check of `a[i]` is not an annotation either: it is a run-time trap,
like division by zero, and the erased language keeps it (`Val.index` is
shared by both evaluators). What the refinement buys is `erased_soundness`:
in a well-typed program the trap never fires.
-/

namespace Goose.Core

/-- Erased (target) expressions: no ascriptions. -/
inductive UExpr where
  | atom (a : Atom)
  | binop (op : BinOp) (a b : Atom)
  | wbinop (k : IntTy) (op : BinOp) (a b : Atom)
  | let_ (x : Var) (e₁ e₂ : UExpr)
  | ite (c : Atom) (e₁ e₂ : UExpr)
  | guard (c : Atom) (eElse rest : UExpr)
  | call (f : FName) (args : List Atom)
  | len (a : Atom)
  | index (a i : Atom)
  | cast (a : Atom) (T : RType)
  deriving Repr

/-- Erased function definitions: parameter names only, no refinements. -/
structure UFnDef where
  params : List Var
  body : UExpr
  deriving Repr

abbrev UProgram := List (FName × UFnDef)

/-- An unchecked (release) fixed-width primitive agrees with the checked
(debug) one wherever the checked one does not go wrong: the two differ only
on a signed result out of range, which the debug build traps and the
release build wraps. -/
theorem IntTy.evalOp_unchecked {k : IntTy} {op : BinOp} {va vb v : Val}
    (h : k.evalOp true op va vb = some v) : k.evalOp false op va vb = some v := by
  have hfit : ∀ {x : Int}, k.fit true x = some v → k.fit false x = some v := fun {x} hx => by
    unfold IntTy.fit at hx ⊢
    cases hs : k.signed <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false] at hx ⊢
    · exact hx
    · by_cases hr : k.min ≤ x ∧ x ≤ k.max
      · simp only [hr, and_self, ite_true] at hx ⊢; exact hx
      · simp only [hr, ite_false] at hx; cases hx
  cases op <;> cases va <;> cases vb <;> simp only [IntTy.evalOp] at h ⊢ <;>
    first | exact h | exact hfit h | (cases h) | skip
  split at h
  · cases h
  · rename_i h0
    simp only [h0, ite_false]
    split at h
    · cases h
    · rename_i hm
      simp only [hm, ite_false]
      exact hfit h

/-- A signed result in range is its own wrap-around: the release build's
arithmetic is `IntTy.wrap` throughout. -/
theorem IntTy.wrap_of_range {k : IntTy} {x : Int} (h1 : k.min ≤ x) (h2 : x ≤ k.max) :
    k.wrap x = x := by
  unfold IntTy.wrap
  cases k <;> simp only [IntTy.signed, IntTy.min, IntTy.max, IntTy.modulus, ite_true,
    Bool.false_eq_true, ite_false] at h1 h2 ⊢
  all_goals first
    | (rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
    | (rw [Int.emod_eq_of_lt h1 (by omega)])

/-- Evaluation of erased expressions. No annotation is checked; casts are.
Fixed-width arithmetic is the release build's: signed results wrap. -/
def UExpr.eval (φ : FEnv) (ρ : Env) : UExpr → Res
  | .atom a => .val (a.eval ρ)
  | .binop op a b => .ofOption (op.eval (a.eval ρ) (b.eval ρ))
  | .wbinop k op a b => .ofOption (k.evalOp false op (a.eval ρ) (b.eval ρ))
  | .let_ x e₁ e₂ =>
    match e₁.eval φ ρ with
    | .val v => e₂.eval φ (ρ.set x v)
    | .abort => .abort
    | .wrong => .wrong
  | .ite c e₁ e₂ =>
    match c.eval ρ with
    | .bool true => e₁.eval φ ρ
    | .bool false => e₂.eval φ ρ
    | _ => .wrong
  | .guard c eElse rest =>
    match c.eval ρ with
    | .bool true => rest.eval φ ρ
    | .bool false => eElse.eval φ ρ
    | _ => .wrong
  | .call f args => φ.call f (args.map (Atom.eval ρ))
  | .len a => .ofOption (a.eval ρ).length?
  | .index a i => .ofOption ((a.eval ρ).index (i.eval ρ))
  | .cast a T => castTo T ρ (a.eval ρ)

/-- An erased function checks only its arity. -/
def UFnDef.run (φ : FEnv) (d : UFnDef) (vs : List Val) : Res :=
  if vs.length = d.params.length then d.body.eval φ (bindArgs d.params vs) else .wrong

def uprogEnv : UProgram → FEnv
  | [] => fun _ => none
  | (f, d) :: P => (uprogEnv P).set f (d.run (uprogEnv P))

/-! ## Erasure -/

def Expr.erase : Expr → UExpr
  | .atom a => .atom a
  | .binop op a b => .binop op a b
  | .wbinop k op a b => .wbinop k op a b
  | .let_ x e₁ e₂ => .let_ x e₁.erase e₂.erase
  | .ite c e₁ e₂ => .ite c e₁.erase e₂.erase
  | .guard c eElse rest => .guard c eElse.erase rest.erase
  | .ann e _ => e.erase
  | .call f args => .call f args
  | .len a => .len a
  | .index a i => .index a i
  | .cast a T => .cast a T

def FnDef.erase (d : FnDef) : UFnDef := ⟨d.params.map Prod.fst, d.body.erase⟩

def Program.erase (P : Program) : UProgram := P.map fun fd => (fd.1, fd.2.erase)

/-- `φc` refines to `φe`: wherever a call does not go wrong in `φc`, it
has the same outcome in `φe`. -/
def FEnv.Refines (φc φe : FEnv) : Prop :=
  ∀ f vs, φc.call f vs ≠ .wrong → φe.call f vs = φc.call f vs

/-- Erasure keeps every outcome but going wrong, with no typing assumption. -/
theorem eval_erase_of_eval {φc φe : FEnv} (hr : φc.Refines φe) :
    ∀ (e : Expr) (ρ : Env), e.eval φc ρ ≠ .wrong → e.erase.eval φe ρ = e.eval φc ρ
  | .atom _, _, _ => rfl
  | .binop _ _ _, _, _ => rfl
  | .wbinop k op a b, ρ, h => by
    simp only [Expr.eval] at h
    simp only [Expr.erase, UExpr.eval, Expr.eval]
    cases hc : k.evalOp true op (a.eval ρ) (b.eval ρ) with
    | none => rw [hc] at h; exact absurd rfl h
    | some v => rw [IntTy.evalOp_unchecked hc]
  | .let_ x e₁ e₂, ρ, h => by
    simp only [Expr.eval] at h
    simp only [Expr.erase, UExpr.eval, Expr.eval]
    split at h
    · rename_i v₁ h₁
      rw [eval_erase_of_eval hr e₁ ρ (by rw [h₁]; nofun), h₁]
      exact eval_erase_of_eval hr e₂ _ h
    · rename_i h₁
      rw [eval_erase_of_eval hr e₁ ρ (by rw [h₁]; nofun), h₁]
    · exact absurd rfl h
  | .ite c e₁ e₂, ρ, h => by
    simp only [Expr.eval] at h
    simp only [Expr.erase, UExpr.eval, Expr.eval]
    split at h
    · rename_i hc; rw [hc]; exact eval_erase_of_eval hr e₁ ρ h
    · rename_i hc; rw [hc]; exact eval_erase_of_eval hr e₂ ρ h
    · exact absurd rfl h
  | .guard c eElse rest, ρ, h => by
    simp only [Expr.eval] at h
    simp only [Expr.erase, UExpr.eval, Expr.eval]
    split at h
    · rename_i hc; rw [hc]; exact eval_erase_of_eval hr rest ρ h
    · rename_i hc; rw [hc]; exact eval_erase_of_eval hr eElse ρ h
    · exact absurd rfl h
  | .ann e T, ρ, h => by
    simp only [Expr.eval] at h
    simp only [Expr.erase, Expr.eval]
    split at h
    · rename_i v he
      rw [eval_erase_of_eval hr e ρ (by rw [he]; nofun), he]
      split at h
      · rename_i hT
        simp [hT]
      · exact absurd rfl h
    · rename_i he
      rw [eval_erase_of_eval hr e ρ (by rw [he]; nofun), he]
    · exact absurd rfl h
  | .call f args, ρ, h => hr f _ h
  | .len _, _, _ => rfl
  | .index _ _, _, _ => rfl
  | .cast _ _, _, _ => rfl

/-- A program's checked functions refine its erased ones. -/
theorem progEnv_refines : ∀ (P : Program), (progEnv P).Refines (uprogEnv P.erase)
  | [] => fun _ _ h => absurd rfl h
  | (f, d) :: P => by
    have ih := progEnv_refines P
    intro g vs h
    by_cases hg : g = f
    · subst hg
      simp only [Program.erase, List.map_cons, FEnv.call, uprogEnv, progEnv, FEnv.set, ite_true,
        UFnDef.run, FnDef.run, FnDef.erase, List.length_map] at h ⊢
      split at h
      · rename_i hpre
        simp only [hpre.1, hpre.2, and_self, ite_true]
        split at h
        · rename_i v hb
          refine (eval_erase_of_eval ih d.body _ (by rw [hb]; nofun)).trans ?_
          rw [hb]
          split at h
          · rename_i hret
            simp [hret]
          · exact absurd rfl h
        · rename_i hb
          exact (eval_erase_of_eval ih d.body _ (by rw [hb]; nofun)).trans hb
        · exact absurd rfl h
      · exact absurd rfl h
    · have hc : (progEnv ((f, d) :: P)).call g vs = (progEnv P).call g vs := by
        simp [FEnv.call, progEnv, FEnv.set, hg]
      have hu : (uprogEnv (Program.erase ((f, d) :: P))).call g vs =
          (uprogEnv (Program.erase P)).call g vs := by
        simp [Program.erase, FEnv.call, uprogEnv, FEnv.set, hg]
      rw [hc] at h ⊢
      rw [hu]
      exact ih g vs h

/-- **Erasure.** For a well-typed program, evaluating the erased program
gives exactly the outcome of the checked one: no removed check could fail. -/
theorem erasure {P : Program} (hP : ProgOK P) {Γ : Ctx} {e : Expr} {T : RType}
    (h : HasType (progSigs P) Γ e T) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    e.erase.eval (uprogEnv P.erase) ρ = e.eval (progEnv P) ρ :=
  eval_erase_of_eval (progEnv_refines P) e ρ
    (Res.ne_wrong_of_inTy (program_soundness hP h hρ))

/-- **Soundness of the erased program**, the one that is compiled and run:
it does not go wrong, and it evaluates to a value of the refined type or
aborts at a checked cast. -/
theorem erased_soundness {P : Program} (hP : ProgOK P) {Γ : Ctx} {e : Expr} {T : RType}
    (h : HasType (progSigs P) Γ e T) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    (e.erase.eval (uprogEnv P.erase) ρ).inTy T ρ := by
  rw [erasure hP h hρ]
  exact program_soundness hP h hρ

/-- **Soundness of the erased program, without casts:** it evaluates to a
value of the refined type. -/
theorem erased_soundness_castFree {P : Program} (hP : ProgOK P) (hPc : P.castFree = true)
    {Γ : Ctx} {e : Expr} {T : RType} (h : HasType (progSigs P) Γ e T)
    (he : e.castFree = true) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    ∃ v, e.erase.eval (uprogEnv P.erase) ρ = .val v ∧ T.denote ρ v := by
  rw [erasure hP h hρ]
  exact program_soundness_castFree hP hPc h he hρ

/-- **No signed overflow.** In a well-typed program, the release build, in
which signed arithmetic wraps and no annotation is checked, computes exactly
what the checked semantics computes, in which a signed overflow goes wrong
(the debug build's abort). So no signed operation overflows, and the two
builds never differ. This is `erasure`, under the name of what it says
about overflow. -/
theorem release_eq_debug {P : Program} (hP : ProgOK P) {Γ : Ctx} {e : Expr} {T : RType}
    (h : HasType (progSigs P) Γ e T) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    e.erase.eval (uprogEnv P.erase) ρ = e.eval (progEnv P) ρ :=
  erasure hP h hρ

end Goose.Core
