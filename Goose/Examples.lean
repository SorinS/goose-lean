import Goose.Core.Erasure

/-!
# Worked examples, checked by Lean

1. The verification conditions on page 7 of the tutorial, for reading the
   last element of an array. First as the tutorial states them, over an
   uninterpreted sort of arrays with an uninterpreted `length`: with the
   precondition `0 ≤ length x` the VC is not valid (counterexample
   `length x = 0`); with `0 < length x` it is, by `omega`. Then inside λG,
   with a real slice and a real index `a[i]`: the program type-checks when
   `0 < len a`, or under a guard on it, and is rejected when only
   `0 ≤ len a` is known. Last, a function that returns an index into its
   argument, and a caller that uses it.
2. `guard`: after `guard n > 0 else { … }`, `n - 1` has type `{ν:int | ν ≥ 0}`;
   without the guard it does not.
3. Functions: the tutorial's `inc` and `inc2` (its Ex3 and Ex4), and a
   division whose divisor the signature requires to be non-zero.
4. Index types and the checked cast: `get(a, i: u32 in a)` indexes with no
   obligation, and a caller with an unchecked integer casts it first, which
   aborts where it is out of bounds.

Negative results ("not typable") are proved from `soundness`: a
derivation would make the program evaluate to a value of its type, and
the evaluator shows that it does not.
-/

namespace Goose.Examples

open Goose.Core

/-! ## 1. The tutorial's page-7 verification conditions -/

/-- The tutorial's constraint `c`: for every array `x`, from
`0 ≤ length x`, `n = length x` and `i = n - 1`, conclude
`0 ≤ i ∧ i < length x`. The sort of arrays and `length` are uninterpreted,
so they are quantified over. -/
def vcWeak : Prop :=
  ∀ (Arr : Type) (length : Arr → Int) (x : Arr), 0 ≤ length x →
    ∀ n : Int, n = length x → ∀ i : Int, i = n - 1 → 0 ≤ i ∧ i < length x

/-- The tutorial's constraint `c'`: the same with `0 < length x`. -/
def vcStrong : Prop :=
  ∀ (Arr : Type) (length : Arr → Int) (x : Arr), 0 < length x →
    ∀ n : Int, n = length x → ∀ i : Int, i = n - 1 → 0 ≤ i ∧ i < length x

/-- `c` is not valid: `length x = 0`, `n = 0`, `i = -1` is a counterexample. -/
theorem vcWeak_invalid : ¬ vcWeak := fun h => by
  have := h Unit (fun _ => 0) () (by decide) 0 rfl (-1) rfl
  omega

/-- `c'` is valid, by `omega`: `length x` is just an integer to it. -/
theorem vcStrong_valid : vcStrong := by
  intro _ _ _ _ n _ i _
  omega

/-- So `c'` holds of real slices, with `length` their length. -/
example : ∀ xs : List Int, 0 < (xs.length : Int) → ∀ n : Int, n = xs.length →
    ∀ i : Int, i = n - 1 → 0 ≤ i ∧ i < xs.length :=
  vcStrong_valid (List Int) (fun xs => xs.length)

/-! ### The same program in λG

```
let n = len a;
let i = n - 1;
a[i]
```
-/

/-- No functions. -/
abbrev noFns : Program := []

def lastIdx : Expr :=
  .let_ "n" (.len (.var "a"))
    (.let_ "i" (.binop .sub (.var "n") (.int 1))
      (.index (.var "a") (.var "i")))

/-- `{ν:[]int | 0 ≤ len ν}`: the tutorial's weak precondition. -/
def lenNonneg : RType := ⟨.slice, .le (.const 0) .lenvv⟩

/-- `{ν:[]int | 0 < len ν}`: a non-empty slice. -/
def lenPos : RType := ⟨.slice, .lt (.const 0) .lenvv⟩

/-- The type of `len a`. -/
def lenOfA : RType := ⟨.int, .eq .vv (.len "a")⟩

/-- The context at the index, given `a`'s type. -/
def lastIdxCtx (aTy : RType) : Ctx :=
  [.bind "i" (BinOp.sub.resTy (.var "n") (.int 1)),
   .bind "n" lenOfA,
   .bind "a" aTy]

/-- The VC of the index, as the typing rule generates it, is not valid when
`0 ≤ len a`: the tutorial's counterexample, with `a` empty. -/
theorem lastIdx_vc_weak_invalid :
    ¬ Valid (lastIdxCtx lenNonneg) (inBounds (.var "a") (.var "i")) := by
  intro h
  let ρ : Env := fun x => if x = "i" then .int (-1) else if x = "a" then .slice [] else .int 0
  have hρ : Ctx.holds ρ (lastIdxCtx lenNonneg) := by decide
  have := h ρ hρ
  revert this
  decide

/-- With `0 < len a`, the VC is valid, by `omega`. -/
theorem lastIdx_vc_strong_valid :
    Valid (lastIdxCtx lenPos) (inBounds (.var "a") (.var "i")) := by
  intro ρ hρ
  simp [lastIdxCtx, lenPos, lenOfA, Ctx.holds, Entry.holds, RType.denote, BinOp.resTy,
    Pred.denote, ITerm.denote, Atom.term] at hρ
  simp only [inBounds, Atom.term, Atom.lenTerm, Pred.denote, ITerm.denote]
  omega

/-- With `0 < len a`, the program type-checks: `a[i]` is in bounds. -/
theorem lastIdx_typed :
    HasType (progSigs noFns) [.bind "a" lenPos] lastIdx (.plain .int) := by
  apply HasType.let_ (T₁ := lenOfA)
  · exact HasType.len (AtomTy.var (T := lenPos) (by simp))
  · simp [Ctx.fv, Entry.fv, RType.fv, lenPos, Pred.fv, ITerm.fv]
  · simp [RType.fv, lenOfA, Pred.fv, ITerm.fv]
  · simp [RType.fv, RType.plain, Pred.fv]
  apply HasType.let_ (T₁ := BinOp.sub.resTy (.var "n") (.int 1))
  · exact HasType.binop (AtomTy.var (T := lenOfA) (by simp)) AtomTy.int (fun _ _ => trivial)
  · simp [Ctx.fv, Entry.fv, RType.fv, lenPos, lenOfA, Pred.fv, ITerm.fv]
  · simp [RType.fv, BinOp.resTy, Atom.term, Pred.fv, ITerm.fv]
  · simp [RType.fv, RType.plain, Pred.fv]
  exact HasType.index (AtomTy.var (T := lenPos) (by simp))
    (AtomTy.var (T := BinOp.sub.resTy (.var "n") (.int 1)) (by simp)) rfl
    lastIdx_vc_strong_valid

/-- With only `0 ≤ len a`, the program does not type-check: there is no
derivation at all, by soundness at the empty slice, where `a[i]` is out of
bounds. -/
theorem lastIdx_rejected :
    ¬ HasType (progSigs noFns) [.bind "a" lenNonneg] lastIdx (.plain .int) := by
  intro h
  have hρ : Ctx.holds (fun _ => .slice []) [.bind "a" lenNonneg] := by decide
  have hs := program_soundness (P := noFns) trivial h hρ
  have : lastIdx.eval (progEnv noFns) (fun _ => .slice []) = .wrong := by decide
  rw [this] at hs
  exact hs

/-! ### With a guard instead of a precondition

```
let n = len a;
let c = 0 < n;
guard c else { 0 };
let i = n - 1;
a[i]
```
-/

def lastOr : Expr :=
  .let_ "n" (.len (.var "a"))
    (.let_ "c" (.binop .lt (.int 0) (.var "n"))
      (.guard (.var "c") (.atom (.int 0))
        (.let_ "i" (.binop .sub (.var "n") (.int 1))
          (.index (.var "a") (.var "i")))))

def nPosTy : RType := BinOp.lt.resTy (.int 0) (.var "n")

/-- The context at the index: `a` is any slice, and the guard has added `c`. -/
def lastOrCtx : Ctx :=
  [.bind "i" (BinOp.sub.resTy (.var "n") (.int 1)),
   .cond (Atom.pred (.var "c")),
   .bind "c" nPosTy,
   .bind "n" lenOfA,
   .bind "a" (.plain .slice)]

/-- With no precondition on `a`, the guard alone makes `a[i]` safe. -/
theorem lastOr_typed :
    HasType (progSigs noFns) [.bind "a" (.plain .slice)] lastOr (.plain .int) := by
  apply HasType.let_ (T₁ := lenOfA)
  · exact HasType.len (AtomTy.var (T := .plain .slice) (by simp))
  · simp [Ctx.fv, Entry.fv, RType.fv, RType.plain, Pred.fv]
  · simp [RType.fv, lenOfA, Pred.fv, ITerm.fv]
  · simp [RType.fv, RType.plain, Pred.fv]
  apply HasType.let_ (T₁ := nPosTy)
  · exact HasType.binop AtomTy.int (AtomTy.var (T := lenOfA) (by simp)) (fun _ _ => trivial)
  · simp [Ctx.fv, Entry.fv, RType.fv, RType.plain, lenOfA, Pred.fv, ITerm.fv]
  · simp [nPosTy, RType.fv, BinOp.resTy, Pred.iff, Atom.term, Pred.fv, ITerm.fv]
  · simp [RType.fv, RType.plain, Pred.fv]
  apply HasType.guard (AtomTy.var (T := nPosTy) (by simp))
  · exact HasType.sub (HasType.atom AtomTy.int) ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩
  apply HasType.let_ (T₁ := BinOp.sub.resTy (.var "n") (.int 1))
  · exact HasType.binop (AtomTy.var (T := lenOfA) (by simp)) AtomTy.int (fun _ _ => trivial)
  · simp [Ctx.fv, Entry.fv, RType.fv, RType.plain, lenOfA, nPosTy, BinOp.resTy, Pred.iff,
      Atom.pred, Atom.term, Pred.fv, ITerm.fv]
  · simp [RType.fv, BinOp.resTy, Atom.term, Pred.fv, ITerm.fv]
  · simp [RType.fv, RType.plain, Pred.fv]
  refine HasType.index (AtomTy.var (T := .plain .slice) (by simp))
    (AtomTy.var (T := BinOp.sub.resTy (.var "n") (.int 1)) (by simp)) rfl (fun ρ hρ => ?_)
  simp [lenOfA, nPosTy, Ctx.holds, Entry.holds, RType.denote, RType.plain, BinOp.resTy,
    Atom.pred, Atom.term, Pred.denote, Pred.denote_iff, ITerm.denote] at hρ
  have hn := hρ.2.2.1.2.1 hρ.2.1
  simp only [inBounds, Atom.term, Atom.lenTerm, Pred.denote, ITerm.denote]
  omega

/-- Run it: the last element of `[1, 2, 3]`, and `0` for the empty slice. -/
example : lastOr.eval (progEnv noFns) (fun _ => .slice [1, 2, 3]) = .val (.int 3) := by
  decide
example : lastOr.eval (progEnv noFns) (fun _ => .slice []) = .val (.int 0) := by
  decide

/-! ### An index returned by a function

```
fn lastIndex(a: {ν:[]int | 0 < len ν}) -> {ν:int | 0 ≤ ν ∧ ν < len a} {
  let n = len a; n - 1
}
fn last(b: {ν:[]int | 0 < len ν}) -> int { let j = lastIndex(b); b[j] }
```

At the call, `lastIndex`'s result type is instantiated with `a := b`, so the
measure `len a` becomes `len b`, which is what `b[j]` needs.
-/

def lastIndexDef : FnDef where
  params := [("a", lenPos)]
  ret := ⟨.int, .and (.le (.const 0) .vv) (.lt .vv (.len "a"))⟩
  body := .let_ "n" (.len (.var "a")) (.binop .sub (.var "n") (.int 1))

def lastDef : FnDef where
  params := [("b", lenPos)]
  ret := .plain .int
  body := .let_ "j" (.call "lastIndex" [.var "b"]) (.index (.var "b") (.var "j"))

/-- Newest first: `last` calls `lastIndex`. -/
def sliceProg : Program := [("last", lastDef), ("lastIndex", lastIndexDef)]

theorem lastIndexDef_typed :
    HasType (progSigs []) lastIndexDef.sig.ctx lastIndexDef.body lastIndexDef.ret := by
  apply HasType.let_ (T₁ := lenOfA)
  · exact HasType.len (AtomTy.var (T := lenPos) (by simp [lastIndexDef, FnDef.sig, Sig.ctx]))
  · simp [lastIndexDef, FnDef.sig, Sig.ctx, Ctx.fv, Entry.fv, RType.fv, lenPos, Pred.fv,
      ITerm.fv]
  · simp [RType.fv, lenOfA, Pred.fv, ITerm.fv]
  · simp [lastIndexDef, RType.fv, Pred.fv, ITerm.fv]
  refine HasType.sub
    (HasType.binop (AtomTy.var (T := lenOfA) (by simp)) AtomTy.int (fun _ _ => trivial))
    ⟨rfl, fun ρ v hρ hv => ?_⟩
  simp [lastIndexDef, FnDef.sig, Sig.ctx, lenOfA, lenPos, Ctx.holds, Entry.holds,
    RType.denote, Pred.denote, ITerm.denote] at hρ
  simp [BinOp.resTy, RType.denote, Pred.denote, ITerm.denote, Atom.term] at hv
  simp only [lastIndexDef, RType.denote, Pred.denote, ITerm.denote]
  exact ⟨hv.1, by omega, by omega⟩

/-- The type of `lastIndex(b)`: `lastIndex`'s result with `a := b`. -/
def jTy : RType := lastIndexDef.ret.subst (substOf ["a"] [.var "b"])

theorem lastDef_typed :
    HasType (progSigs [("lastIndex", lastIndexDef)]) lastDef.sig.ctx lastDef.body
      lastDef.ret := by
  apply HasType.let_ (T₁ := jTy)
  · exact HasType.call (s := lastIndexDef.sig) (by simp [progSigs])
      (by simp [lastIndexDef, FnDef.sig]) (by
        refine ⟨AtomTy.var (T := lenPos) (by simp [lastDef, FnDef.sig, Sig.ctx]),
          ⟨rfl, fun ρ v hρ hv => ?_⟩, trivial⟩
        simp [lastDef, FnDef.sig, Sig.ctx, lenPos, Ctx.holds, Entry.holds, RType.denote,
          Pred.denote, ITerm.denote] at hρ
        simp [lenPos, selfTy, selfPred, RType.denote, Pred.denote, ITerm.denote,
          Atom.lenTerm] at hv
        simp only [lastIndexDef, FnDef.sig, lenPos, RType.subst, Pred.subst, ITerm.subst,
          RType.denote, Pred.denote, ITerm.denote]
        exact ⟨hv.1, by omega⟩)
  · simp [lastDef, FnDef.sig, Sig.ctx, Ctx.fv, Entry.fv, RType.fv, lenPos, Pred.fv, ITerm.fv]
  · simp [jTy, lastIndexDef, RType.fv, RType.subst, Pred.subst, ITerm.subst, substOf, lookupD,
      Atom.lenTerm, Pred.fv, ITerm.fv]
  · simp [lastDef, RType.fv, RType.plain, Pred.fv]
  refine HasType.index (AtomTy.var (T := lenPos) (by simp [lastDef, FnDef.sig, Sig.ctx]))
    (AtomTy.var (T := jTy) (by simp)) rfl (fun ρ hρ => ?_)
  simp [jTy, lastIndexDef, lastDef, FnDef.sig, Sig.ctx, lenPos, RType.subst, Pred.subst,
    ITerm.subst, substOf, lookupD, Atom.lenTerm, Ctx.holds, Entry.holds, RType.denote,
    Pred.denote, ITerm.denote] at hρ
  simp only [inBounds, Atom.term, Atom.lenTerm, Pred.denote, ITerm.denote]
  omega

theorem sliceProg_ok : ProgOK sliceProg :=
  ⟨⟨trivial, by simp [lastIndexDef], lastIndexDef_typed⟩, by simp [lastDef], lastDef_typed⟩

/-- A caller with a non-empty slice `s` gets an `int` back from the erased
program, which checks no refinement. -/
theorem last_erased {ρ : Env} (hρ : Ctx.holds ρ [.bind "s" lenPos]) :
    ∃ v, (UExpr.call "last" [.var "s"]).eval (uprogEnv sliceProg.erase) ρ = .val v ∧
      (RType.plain .int).denote ρ v := by
  have h : HasType (progSigs sliceProg) [.bind "s" lenPos] (.call "last" [.var "s"])
      ((RType.plain .int).subst (substOf ["b"] [.var "s"])) :=
    HasType.call (s := lastDef.sig) (by simp [progSigs, sliceProg])
      (by simp [lastDef, FnDef.sig]) (by
        refine ⟨AtomTy.var (T := lenPos) (by simp), ⟨rfl, fun ρ v hρ hv => ?_⟩, trivial⟩
        simp [lenPos, Ctx.holds, Entry.holds, RType.denote, Pred.denote, ITerm.denote] at hρ
        simp [lenPos, selfTy, selfPred, RType.denote, Pred.denote, ITerm.denote,
          Atom.lenTerm] at hv
        simp only [lastDef, FnDef.sig, lenPos, RType.subst, Pred.subst, ITerm.subst,
          RType.denote, Pred.denote, ITerm.denote]
        exact ⟨hv.1, by omega⟩)
  exact erased_soundness_castFree sliceProg_ok rfl h rfl hρ

/-- Run it: `last([1, 2, 3]) = 3`. On the empty slice the checked semantics
refuses the call (its precondition fails), and the erased program, which
checks no precondition, goes wrong at `b[-1]`: the bounds trap is real, and
only the refinement rules it out. -/
example : (Expr.call "last" [.var "s"]).eval (progEnv sliceProg)
    (fun _ => .slice [1, 2, 3]) = .val (.int 3) := by
  decide
example : (Expr.call "last" [.var "s"]).eval (progEnv sliceProg) (fun _ => .slice []) = .wrong := by
  decide
example : (UExpr.call "last" [.var "s"]).eval (uprogEnv sliceProg.erase)
    (fun _ => .slice []) = .wrong := by
  decide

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
    simp [nCtx, Ctx.holds, Entry.holds, RType.plain, RType.denote, Pred.denote, Val.hasTy]
  have hs := program_soundness (P := noFns) trivial h hρ
  have : (Expr.binop .sub (.var "n") (.int 1)).eval (progEnv noFns) (fun _ => .int 0) =
      .val (.int (-1)) := by decide
  rw [this] at hs
  simp [Res.inTy, natTy, RType.denote, Pred.denote_ge, ITerm.denote] at hs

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
    ∃ v, safeQuot.erase.eval (uprogEnv prog.erase) ρ = .val v ∧ (RType.plain .int).denote ρ v :=
  erased_soundness_castFree prog_ok rfl safeQuot_typed rfl hρ

/-- Run it: `inc2(5) = 5`, `div(7, 2) = 3`, and `div(7, 0)` is refused by
the checked semantics (its precondition fails). -/
example : (Expr.call "inc2" [.int 5]).eval (progEnv prog) (fun _ => .int 0) = .val (.int 5) := by
  decide
example : (Expr.call "div" [.int 7, .int 2]).eval (progEnv prog) (fun _ => .int 0) =
    .val (.int 3) := by
  decide
example : (Expr.call "div" [.int 7, .int 0]).eval (progEnv prog) (fun _ => .int 0) = .wrong := by
  decide

/-! ## 4. Index types and the checked cast

```
fn get(a: []int, i: u32 in a) -> int { a[i] }
fn at(a: []int, n: int) -> int { let j = n as u32 in a; get(a, j) }
```

`get`'s parameter type is its precondition. `at` has none: the cast tests
`0 ≤ n ∧ n < len a` at run time, and aborts where the test fails.
-/

def getDef : FnDef where
  params := [("a", .plain .slice), ("i", RType.idx "a")]
  ret := .plain .int
  body := .index (.var "a") (.var "i")

def atDef : FnDef where
  params := [("a", .plain .slice), ("n", .plain .int)]
  ret := .plain .int
  body := .let_ "j" (.cast (.var "n") (RType.idx "a")) (.call "get" [.var "a", .var "j"])

/-- Newest first: `at` calls `get`. -/
def idxProg : Program := [("at", atDef), ("get", getDef)]

/-- An index of type `u32 in a` needs no proof at `a[i]`. -/
theorem getDef_typed : HasType (progSigs []) getDef.sig.ctx getDef.body getDef.ret :=
  HasType.index_idx (AtomTy.var (T := .plain .slice) (by simp [getDef, FnDef.sig, Sig.ctx]))
    (by simp [getDef, FnDef.sig, Sig.ctx])

theorem atDef_typed :
    HasType (progSigs [("get", getDef)]) atDef.sig.ctx atDef.body atDef.ret := by
  apply HasType.let_ (T₁ := RType.idx "a")
  · exact HasType.cast (AtomTy.var (T := .plain .int) (by simp [atDef, FnDef.sig, Sig.ctx]))
      (.inr ⟨rfl, rfl⟩)
  · simp [atDef, FnDef.sig, Sig.ctx, Ctx.fv, Entry.fv, RType.fv, RType.plain, Pred.fv]
  · simp [RType.idx, RType.fv, Pred.fv, ITerm.fv]
  · simp [atDef, RType.fv, RType.plain, Pred.fv]
  -- `get(a, j)`: `j : u32 in a` meets `get`'s `i : u32 in a` with `a := a`.
  have hcall := HasType.call (Δ := progSigs [("get", getDef)])
    (Γ := .bind "j" (RType.idx "a") :: atDef.sig.ctx)
    (f := "get") (args := [.var "a", .var "j"]) (s := getDef.sig) (by simp [progSigs])
    (by simp [getDef, FnDef.sig]) (by
      refine ⟨AtomTy.var (T := .plain .slice) (by simp [atDef, FnDef.sig, Sig.ctx]),
        ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩,
        AtomTy.var (T := RType.idx "a") (by simp), ⟨rfl, fun ρ v hρ hv => ?_⟩, trivial⟩
      simp [atDef, FnDef.sig, Sig.ctx, RType.idx, RType.plain, Ctx.holds, Entry.holds,
        RType.denote, Pred.denote, ITerm.denote] at hρ
      simp [RType.idx, selfTy, selfPred, RType.denote, Pred.denote, ITerm.denote,
        Atom.term] at hv
      simp [getDef, FnDef.sig, RType.idx, RType.subst, Pred.subst, ITerm.subst, substOf,
        lookupD, Atom.lenTerm, RType.denote, Pred.denote, ITerm.denote]
      exact ⟨hv.1, by omega, by omega⟩)
  exact HasType.sub hcall ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩

theorem idxProg_ok : ProgOK idxProg :=
  ⟨⟨trivial, by simp [getDef], getDef_typed⟩, by simp [atDef], atDef_typed⟩

/-- `at(s, n)`, for any slice and any integer, in the erased program: it
returns an `int` or aborts at the cast; it never indexes out of bounds. -/
theorem at_erased {ρ : Env}
    (hρ : Ctx.holds ρ [.bind "s" (.plain .slice), .bind "n" (.plain .int)]) :
    ((Expr.call "at" [.var "s", .var "n"]).erase.eval (uprogEnv idxProg.erase) ρ).inTy
      ((RType.plain .int).subst (substOf ["a", "n"] [.var "s", .var "n"])) ρ :=
  erased_soundness idxProg_ok (HasType.call (s := atDef.sig) (by simp [progSigs, idxProg])
    (by simp [atDef, FnDef.sig]) (by
      exact ⟨AtomTy.var (T := .plain .slice) (by simp), ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩,
        AtomTy.var (T := .plain .int) (by simp), ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩,
        trivial⟩)) hρ

/-- Run it on `s = [1, 2, 3]`: `at(s, 1) = 2`; `at(s, 5)` aborts at the cast,
in the checked and in the erased program alike, since erasure keeps casts. -/
example : (Expr.call "at" [.var "s", .int 1]).eval (progEnv idxProg)
    (fun _ => .slice [1, 2, 3]) = .val (.int 2) := by
  decide
example : (Expr.call "at" [.var "s", .int 5]).eval (progEnv idxProg)
    (fun _ => .slice [1, 2, 3]) = .abort := by
  decide
example : (UExpr.call "at" [.var "s", .int 5]).eval (uprogEnv idxProg.erase)
    (fun _ => .slice [1, 2, 3]) = .abort := by
  decide

end Goose.Examples
