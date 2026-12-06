import Goose.Core.Erasure

/-!
# Worked examples, checked by Lean

1. The verification conditions on page 7 of the tutorial, for reading the
   last element of an array. Slices are phase 2, so `len` is an integer
   variable with `0 ≤ len`. With precondition `0 ≤ len` the VC is not valid
   (counterexample `len = 0`); with `0 < len` it is, by `omega`. Both are
   shown as plain propositions, then inside λG.
2. `guard`: after `guard n > 0 else { … }`, `n - 1` has type `{ν:int | ν ≥ 0}`;
   without the guard it does not.
3. Functions: the tutorial's `inc` and `inc2` (its Ex3 and Ex4), and a
   division whose divisor the signature requires to be non-zero.

Negative results ("not typable") are proved from `soundness`: a
derivation would make the program evaluate to a value of its type, and
the evaluator shows that it does not.
-/

namespace Goose.Examples

open Goose.Core

/-! ## 1. The tutorial's page-7 verification conditions -/

/-- The tutorial's constraint `c`: from `0 ≤ len`, `n = len` and `i = n - 1`,
conclude `0 ≤ i ∧ i < len`. -/
def vcWeak : Prop :=
  ∀ len : Int, 0 ≤ len → ∀ n : Int, n = len → ∀ i : Int, i = n - 1 → 0 ≤ i ∧ i < len

/-- The tutorial's constraint `c'`: the same with `0 < len`. -/
def vcStrong : Prop :=
  ∀ len : Int, 0 < len → ∀ n : Int, n = len → ∀ i : Int, i = n - 1 → 0 ≤ i ∧ i < len

/-- `c` is not valid: `len = 0`, `n = 0`, `i = -1` is a counterexample. -/
theorem vcWeak_invalid : ¬ vcWeak := fun h => by
  have := h 0 (by decide) 0 rfl (-1) rfl
  omega

/-- `c'` is valid, by `omega`. -/
theorem vcStrong_valid : vcStrong := by
  intro len _ n _ i _
  omega

/-! ### The same program in λG

```
let n = len;
let i = n - 1;
(i : {ν:int | 0 ≤ ν ∧ ν < len})
```
-/

/-- No functions. -/
abbrev noFns : Program := []

/-- `{ν:int | 0 ≤ ν ∧ ν < len}`: an index into something of length `len`. -/
def idxTy : RType := ⟨.int, .and (.le (.const 0) .vv) (.lt .vv (.var "len"))⟩

def lastIdx : Expr :=
  .let_ "n" (.atom (.var "len"))
    (.let_ "i" (.binop .sub (.var "n") (.int 1))
      (.ann (.atom (.var "i")) idxTy))

def lenNonneg : RType := ⟨.int, .le (.const 0) .vv⟩
def lenPos : RType := ⟨.int, .lt (.const 0) .vv⟩

/-- The context at the ascription, given `len`'s type. -/
def lastIdxCtx (lenTy : RType) : Ctx :=
  [.bind "i" (BinOp.sub.resTy (.var "n") (.int 1)),
   .bind "n" (selfTy .int (.var "len")),
   .bind "len" lenTy]

/-- The VC of the ascription, as the subtyping judgement generates it, is not
valid when `0 ≤ len`: the tutorial's counterexample. -/
theorem lastIdx_vc_weak_invalid :
    ¬ Sub (lastIdxCtx lenNonneg) (selfTy .int (.var "i")) idxTy := by
  intro ⟨_, h⟩
  let ρ : Env := fun x => if x = "i" then .int (-1) else .int 0
  have hρ : Ctx.holds ρ (lastIdxCtx lenNonneg) := by
    simp [ρ, lastIdxCtx, lenNonneg, Ctx.holds, Entry.holds, RType.denote, BinOp.resTy, selfTy,
      selfPred, Pred.denote, ITerm.denote, Atom.term, Val.ty]
  have := h ρ (.int (-1)) hρ (by
    simp [ρ, RType.denote, selfTy, selfPred, Pred.denote, ITerm.denote, Atom.term, Val.ty])
  simp [ρ, idxTy, RType.denote, Pred.denote, ITerm.denote] at this

/-- With `0 < len`, the VC is valid, by `omega`. -/
theorem lastIdx_vc_strong_valid :
    Sub (lastIdxCtx lenPos) (selfTy .int (.var "i")) idxTy := by
  refine ⟨rfl, fun ρ v hρ hv => ?_⟩
  simp [lastIdxCtx, lenPos, Ctx.holds, Entry.holds, RType.denote, BinOp.resTy, selfTy,
    selfPred, Pred.denote, ITerm.denote, Atom.term] at hρ hv
  simp only [idxTy, RType.denote, Pred.denote, ITerm.denote]
  exact ⟨hv.1, by omega, by omega⟩

/-- With `0 < len`, the program type-checks. -/
theorem lastIdx_typed :
    HasType (progSigs noFns) [.bind "len" lenPos] lastIdx idxTy := by
  apply HasType.let_ (T₁ := selfTy .int (.var "len"))
  · exact HasType.atom (AtomTy.var (T := lenPos) (by simp))
  · simp [Ctx.fv, Entry.fv, RType.fv, lenPos, Pred.fv, ITerm.fv]
  · simp [RType.fv, selfTy, selfPred, Pred.fv, ITerm.fv, Atom.term]
  · simp [RType.fv, idxTy, Pred.fv, ITerm.fv]
  apply HasType.let_ (T₁ := BinOp.sub.resTy (.var "n") (.int 1))
  · exact HasType.binop (AtomTy.var (T := selfTy .int (.var "len")) (by simp)) AtomTy.int
      (fun _ _ => trivial)
  · simp [Ctx.fv, Entry.fv, RType.fv, lenPos, selfTy, selfPred, Atom.term, Pred.fv, ITerm.fv]
  · simp [RType.fv, BinOp.resTy, Atom.term, Pred.fv, ITerm.fv]
  · simp [RType.fv, idxTy, Pred.fv, ITerm.fv]
  apply HasType.ann
  exact HasType.sub
    (HasType.atom (AtomTy.var (T := BinOp.sub.resTy (.var "n") (.int 1)) (by simp)))
    lastIdx_vc_strong_valid

/-- With only `0 ≤ len`, the program does not type-check: there is no
derivation at all, by soundness at `len = 0`. -/
theorem lastIdx_rejected :
    ¬ HasType (progSigs noFns) [.bind "len" lenNonneg] lastIdx idxTy := by
  intro h
  have hρ : Ctx.holds (fun _ => .int 0) [.bind "len" lenNonneg] := by
    simp [Ctx.holds, Entry.holds, lenNonneg, RType.denote, Pred.denote, ITerm.denote, Val.ty]
  obtain ⟨v, hv, _⟩ := program_soundness (P := noFns) trivial h hρ
  have : lastIdx.eval (progEnv noFns) (fun _ => .int 0) = none := by decide
  rw [this] at hv
  cases hv

/-! ## 2. `guard`

```
let c = 0 < n;
guard c else { 0 };
n - 1                  // : {ν:int | ν ≥ 0}
```
-/

def natTy : RType := ⟨.int, .ge .vv (.const 0)⟩

def nCtx : Ctx := [.bind "n" (.plain .int)]

def cTy : RType := BinOp.lt.resTy (.int 0) (.var "n")

/-- The context after the guard: `n`, `c ↔ 0 < n`, and the path condition `c`. -/
def afterGuard : Ctx := [.cond (Atom.pred (.var "c")), .bind "c" cTy, .bind "n" (.plain .int)]

def decr : Expr :=
  .let_ "c" (.binop .lt (.int 0) (.var "n"))
    (.guard (.var "c") (.atom (.int 0))
      (.binop .sub (.var "n") (.int 1)))

/-- Under `guard n > 0`, `n - 1` has type `{ν:int | ν ≥ 0}`. -/
theorem guard_decr :
    HasType (progSigs noFns) afterGuard (.binop .sub (.var "n") (.int 1)) natTy := by
  refine HasType.sub
    (HasType.binop (AtomTy.var (T := .plain .int) (by simp [afterGuard])) AtomTy.int
      (fun _ _ => trivial)) ⟨rfl, fun ρ v hρ hv => ?_⟩
  simp [afterGuard, cTy, Ctx.holds, Entry.holds, RType.denote, RType.plain, BinOp.resTy,
    Atom.pred, Atom.term, Pred.denote, Pred.denote_iff, ITerm.denote] at hρ hv
  have hn := hρ.2.1.2.1 hρ.1
  simp only [natTy, RType.denote, Pred.denote_ge, ITerm.denote]
  exact ⟨hv.1, by omega⟩

/-- The whole block, with its else branch, has type `{ν:int | ν ≥ 0}`. -/
theorem decr_typed : HasType (progSigs noFns) nCtx decr natTy := by
  apply HasType.let_ (T₁ := cTy)
  · exact HasType.binop AtomTy.int (AtomTy.var (T := .plain .int) (by simp [nCtx]))
      (fun _ _ => trivial)
  · simp [nCtx, Ctx.fv, Entry.fv, RType.fv, RType.plain, Pred.fv]
  · simp [cTy, RType.fv, BinOp.resTy, Pred.iff, Atom.term, Pred.fv, ITerm.fv]
  · simp [natTy, RType.fv, Pred.ge, Pred.fv, ITerm.fv]
  apply HasType.guard (AtomTy.var (T := cTy) (by simp))
  · exact HasType.sub (HasType.atom AtomTy.int)
      ⟨rfl, fun _ v _ hv => by
        simp [selfTy, selfPred, RType.denote, Pred.denote, ITerm.denote, Atom.term] at hv
        simp only [natTy, RType.denote, Pred.denote_ge, ITerm.denote]
        exact ⟨hv.1, by omega⟩⟩
  · exact guard_decr

/-- Without the guard, `n - 1 : {ν:int | ν ≥ 0}` has no derivation
(soundness at `n = 0`). -/
theorem unguarded_decr_rejected :
    ¬ HasType (progSigs noFns) nCtx (.binop .sub (.var "n") (.int 1)) natTy := by
  intro h
  have hρ : Ctx.holds (fun _ => .int 0) nCtx := by
    simp [nCtx, Ctx.holds, Entry.holds, RType.plain, RType.denote, Pred.denote, Val.ty]
  obtain ⟨v, hv, hT⟩ := program_soundness (P := noFns) trivial h hρ
  simp [Expr.eval, BinOp.eval, Atom.eval] at hv
  subst hv
  simp [natTy, RType.denote, Pred.denote_ge, ITerm.denote] at hT

/-! ## 3. Functions

```
fn inc(x: nat) -> {ν:int | x < ν} { x + 1 }
fn inc2(y: pos) -> pos { let z = y - 1; inc(z) }
fn div(a: int, b: {ν:int | ν ≠ 0}) -> int { a / b }
```
-/

def posTy : RType := ⟨.int, .gt .vv (.const 0)⟩
def nonzeroTy : RType := ⟨.int, .not (.eq .vv (.const 0))⟩

def incDef : FnDef where
  params := [("x", natTy)]
  ret := ⟨.int, .lt (.var "x") .vv⟩
  body := .binop .add (.var "x") (.int 1)

def inc2Def : FnDef where
  params := [("y", posTy)]
  ret := posTy
  body := .let_ "z" (.binop .sub (.var "y") (.int 1)) (.call "inc" [.var "z"])

def divDef : FnDef where
  params := [("a", .plain .int), ("b", nonzeroTy)]
  ret := .plain .int
  body := .binop .div (.var "a") (.var "b")

/-- Newest first: `div` and `inc2` may call `inc`. -/
def prog : Program := [("div", divDef), ("inc2", inc2Def), ("inc", incDef)]

theorem incDef_typed : HasType (progSigs []) incDef.sig.ctx incDef.body incDef.ret := by
  refine HasType.sub
    (HasType.binop (AtomTy.var (T := natTy) (by simp [incDef, FnDef.sig, Sig.ctx])) AtomTy.int
      (fun _ _ => trivial)) ⟨rfl, fun ρ v _ hv => ?_⟩
  simp [BinOp.resTy, RType.denote, Pred.denote, ITerm.denote, Atom.term] at hv
  simp only [incDef, RType.denote, Pred.denote, ITerm.denote]
  exact ⟨hv.1, by omega⟩

/-- The context of `inc2` after `let z = y - 1`. -/
def inc2Ctx : Ctx :=
  [.bind "z" (BinOp.sub.resTy (.var "y") (.int 1)), .bind "y" posTy]

theorem inc2Def_typed :
    HasType (progSigs [("inc", incDef)]) inc2Def.sig.ctx inc2Def.body inc2Def.ret := by
  apply HasType.let_ (T₁ := BinOp.sub.resTy (.var "y") (.int 1))
  · exact HasType.binop
      (AtomTy.var (T := posTy) (by simp [inc2Def, FnDef.sig, Sig.ctx])) AtomTy.int
      (fun _ _ => trivial)
  · simp [inc2Def, FnDef.sig, Sig.ctx, Ctx.fv, Entry.fv, RType.fv, posTy, Pred.gt, Pred.fv,
      ITerm.fv]
  · simp [RType.fv, BinOp.resTy, Atom.term, Pred.fv, ITerm.fv]
  · simp [inc2Def, RType.fv, posTy, Pred.gt, Pred.fv, ITerm.fv]
  -- `inc(z)`: the argument meets `nat[x := z]`; the result `{ν | z < ν}` is a `pos`.
  have hcall := HasType.call (Δ := progSigs [("inc", incDef)]) (Γ := inc2Ctx)
    (f := "inc") (args := [.var "z"]) (s := incDef.sig) (by simp [progSigs])
    (by simp [incDef, FnDef.sig]) (by
      refine ⟨AtomTy.var (T := BinOp.sub.resTy (.var "y") (.int 1)) (by simp [inc2Ctx]),
        ⟨rfl, fun ρ v hρ hv => ?_⟩, trivial⟩
      simp [inc2Ctx, posTy, Ctx.holds, Entry.holds, RType.denote, BinOp.resTy, Atom.term,
        Pred.denote, Pred.denote_gt, ITerm.denote] at hρ
      simp [natTy, selfTy, selfPred, RType.denote, Pred.denote, ITerm.denote, Atom.term] at hv
      simp only [incDef, FnDef.sig, natTy, RType.subst, Pred.ge, Pred.subst, ITerm.subst,
        RType.denote, Pred.denote, ITerm.denote, substOf, lookupD, List.map, List.zip,
        List.zipWith]
      exact ⟨hv.1, by omega⟩)
  refine HasType.sub hcall ⟨rfl, fun ρ v hρ hv => ?_⟩
  simp [inc2Def, FnDef.sig, Sig.ctx, posTy, Ctx.holds, Entry.holds, RType.denote, BinOp.resTy, Atom.term,
    Pred.denote, Pred.denote_gt, ITerm.denote] at hρ
  simp [incDef, FnDef.sig, RType.subst, RType.denote, Pred.subst, ITerm.subst, substOf, lookupD,
    Atom.term, Pred.denote, ITerm.denote] at hv
  simp only [inc2Def, posTy, RType.denote, Pred.denote_gt, ITerm.denote]
  exact ⟨hv.1, by omega⟩

theorem divDef_typed :
    HasType (progSigs [("inc2", inc2Def), ("inc", incDef)]) divDef.sig.ctx divDef.body
      divDef.ret := by
  refine HasType.sub
    (HasType.binop
      (AtomTy.var (T := .plain .int) (by simp [divDef, FnDef.sig, Sig.ctx]))
      (AtomTy.var (T := nonzeroTy) (by simp [divDef, FnDef.sig, Sig.ctx]))
      (fun ρ hρ => ?_)) ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩
  simp [divDef, FnDef.sig, Sig.ctx, nonzeroTy, Ctx.holds, Entry.holds, RType.denote,
    Pred.denote, ITerm.denote] at hρ
  simp [BinOp.pre, Atom.term, Pred.denote, ITerm.denote]
  exact hρ.2.2

/-- The program is well typed, so its functions meet their signatures. -/
theorem prog_ok : ProgOK prog :=
  ⟨⟨⟨trivial, by simp [incDef], incDef_typed⟩, by simp [inc2Def], inc2Def_typed⟩,
    by simp [divDef], divDef_typed⟩

theorem prog_sat : FSat (progEnv prog) (progSigs prog) := progEnv_sat prog_ok

/-- A caller may divide only by something it has shown to be non-zero:

```
let c = d == 0;
if c { 0 } else { div(a, d) }
```
-/
def safeQuot : Expr :=
  .let_ "c" (.binop .eq (.var "d") (.int 0))
    (.ite (.var "c") (.atom (.int 0)) (.call "div" [.var "a", .var "d"]))

def adCtx : Ctx := [.bind "a" (.plain .int), .bind "d" (.plain .int)]

def eqTy : RType := BinOp.eq.resTy (.var "d") (.int 0)

theorem safeQuot_typed : HasType (progSigs prog) adCtx safeQuot (.plain .int) := by
  apply HasType.let_ (T₁ := eqTy)
  · exact HasType.binop (AtomTy.var (T := .plain .int) (by simp [adCtx])) AtomTy.int
      (fun _ _ => trivial)
  · simp [adCtx, Ctx.fv, Entry.fv, RType.fv, RType.plain, Pred.fv]
  · simp [eqTy, RType.fv, BinOp.resTy, Pred.iff, Atom.term, Pred.fv, ITerm.fv]
  · simp [RType.fv, RType.plain, Pred.fv]
  apply HasType.ite (AtomTy.var (T := eqTy) (by simp))
  · exact HasType.sub (HasType.atom AtomTy.int) ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩
  -- the else branch: `¬c`, so `d ≠ 0` and the call meets `div`'s signature
  have hcall := HasType.call (Δ := progSigs prog)
    (Γ := .cond (.not (Atom.pred (.var "c"))) :: .bind "c" eqTy :: adCtx)
    (f := "div") (args := [.var "a", .var "d"]) (s := divDef.sig) (by simp [progSigs, prog])
    (by simp [divDef, FnDef.sig]) (by
      refine ⟨AtomTy.var (T := .plain .int) (by simp [adCtx]),
        ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩,
        AtomTy.var (T := .plain .int) (by simp [adCtx]),
        ⟨rfl, fun ρ v hρ hv => ?_⟩, trivial⟩
      simp [adCtx, eqTy, Ctx.holds, Entry.holds, RType.denote, RType.plain, BinOp.resTy,
        Atom.pred, Atom.term, Pred.denote, Pred.denote_iff, ITerm.denote] at hρ
      simp [nonzeroTy, selfTy, selfPred, RType.denote, Pred.denote, ITerm.denote, Atom.term] at hv
      have hd : (ρ "d").toInt ≠ 0 := fun h => by
        have := hρ.2.1.2.2 h
        rw [hρ.1] at this
        cases this
      simp only [divDef, FnDef.sig, nonzeroTy, RType.subst, Pred.subst, ITerm.subst,
        RType.denote, Pred.denote, ITerm.denote]
      exact ⟨hv.1, by omega⟩)
  exact HasType.sub hcall ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩

/-- What erasure buys for this caller: the compiled (erased) program, which
checks nothing, still never divides by zero and always returns an `int`. -/
theorem safeQuot_erased {ρ : Env} (hρ : Ctx.holds ρ adCtx) :
    ∃ v, safeQuot.erase.eval (uprogEnv prog.erase) ρ = some v ∧ (RType.plain .int).denote ρ v :=
  erased_soundness prog_ok safeQuot_typed hρ

/-- Run it: `inc2(5) = 5`, `div(7, 2) = 3`, and `div(7, 0)` is refused by
the checked semantics (its precondition fails). -/
example : (Expr.call "inc2" [.int 5]).eval (progEnv prog) (fun _ => .int 0) = some (.int 5) := by
  decide
example : (Expr.call "div" [.int 7, .int 2]).eval (progEnv prog) (fun _ => .int 0) =
    some (.int 3) := by
  decide
example : (Expr.call "div" [.int 7, .int 0]).eval (progEnv prog) (fun _ => .int 0) = none := by
  decide

end Goose.Examples
