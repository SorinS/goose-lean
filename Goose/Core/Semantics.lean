import Goose.Core.Syntax

/-!
# λG: semantics

* The refinement logic is denoted into Lean propositions (`Pred.denote`),
  which are decidable (`Pred.decDenote`), so an annotation can also be
  checked at run time.
* Expressions have a total big-step evaluator, `Expr.eval`. Phase 1 has no
  recursion, so evaluation is a function. Its outcome (`Res`) is a value,
  an abort, or going wrong. It aborts when a checked cast `a as T` fails:
  that is a defined outcome, which the program asked for. It goes wrong on
  a primitive applied to the wrong kind of value, division by zero, an
  index out of bounds, a call of an unknown function or with the wrong
  number of arguments, a signed fixed-width result out of range, or a
  failed run-time check of an annotation.
* This is the *checked* semantics: every annotation is checked when it is
  reached (ascriptions, and each function's parameter and result
  refinements). Erasure (Goose/Core/Erasure.lean) removes the checks.
-/

namespace Goose.Core

/-- Run-time environments: total maps from variables to values. -/
abbrev Env := Var → Val

def Env.set (ρ : Env) (x : Var) (v : Val) : Env :=
  fun y => if y = x then v else ρ y

@[simp] theorem Env.set_same (ρ : Env) (x : Var) (v : Val) : ρ.set x v x = v := by
  simp [Env.set]

theorem Env.set_other (ρ : Env) {x y : Var} (v : Val) (h : y ≠ x) : ρ.set x v y = ρ y := by
  simp [Env.set, h]

/-! ## Values -/

/-- Whether `v` is a value of base type `B`. An integer is an `int` whatever
it is, and a value of a fixed-width type when it is in the type's range, so
`x : u32` gives `0 ≤ x ≤ 2^32 - 1` in every verification condition. -/
def Val.hasTy : Val → BaseTy → Bool
  | .int _, .int => true
  | .int n, .word k => decide (k.min ≤ n ∧ n ≤ k.max)
  | .bool _, .bool => true
  | .slice _, .slice => true
  | _, _ => false

/-- The numeric base types: `int` and the fixed-width integers. -/
def BaseTy.isNum : BaseTy → Bool
  | .int | .word _ => true
  | .bool | .slice => false

/-- The integer a value stands for in the logic. A boolean reads as `0`; the
logic is unsorted, and well-typed programs never read a boolean as an
integer. -/
def Val.toInt : Val → Int
  | .int n => n
  | .bool _ => 0
  | .slice _ => 0

/-- The boolean a value stands for in the logic; an integer reads as `false`. -/
def Val.toBool : Val → Bool
  | .bool b => b
  | .int _ => false
  | .slice _ => false

/-- The measure `len`: a slice's length. Anything else reads as `0`, as
with `toInt` and `toBool`. -/
def Val.len : Val → Int
  | .slice xs => xs.length
  | .int _ => 0
  | .bool _ => 0

@[simp] theorem Val.toInt_int (n : Int) : (Val.int n).toInt = n := rfl
@[simp] theorem Val.toInt_bool (b : Bool) : (Val.bool b).toInt = 0 := rfl
@[simp] theorem Val.toBool_bool (b : Bool) : (Val.bool b).toBool = b := rfl
@[simp] theorem Val.toBool_int (n : Int) : (Val.int n).toBool = false := rfl
@[simp] theorem Val.len_slice (xs : List Int) : (Val.slice xs).len = xs.length := rfl

theorem Val.hasTy_int {v : Val} : v.hasTy .int = true ↔ ∃ n, v = .int n := by
  cases v <;> simp [Val.hasTy]

theorem Val.hasTy_word {v : Val} {k : IntTy} :
    v.hasTy (.word k) = true ↔ ∃ n, v = .int n ∧ k.min ≤ n ∧ n ≤ k.max := by
  cases v <;> simp [Val.hasTy]

theorem Val.hasTy_bool {v : Val} : v.hasTy .bool = true ↔ ∃ b, v = .bool b := by
  cases v <;> simp [Val.hasTy]

theorem Val.hasTy_slice {v : Val} : v.hasTy .slice = true ↔ ∃ xs, v = .slice xs := by
  cases v <;> simp [Val.hasTy]

/-- A value of a numeric type is an integer. -/
theorem Val.hasTy_num {v : Val} {B : BaseTy} (hB : B.isNum = true) (h : v.hasTy B = true) :
    ∃ n, v = .int n := by
  cases B with
  | int => exact Val.hasTy_int.1 h
  | word k => obtain ⟨n, hn, _⟩ := Val.hasTy_word.1 h; exact ⟨n, hn⟩
  | bool | slice => cases hB

/-! ## Denotation of the refinement logic -/

/-- `ITerm.denote ρ v t`: the integer `t` denotes when the program variables
are `ρ` and the value variable `ν` is `v`. -/
def ITerm.denote (ρ : Env) (v : Val) : ITerm → Int
  | .const n => n
  | .var x => (ρ x).toInt
  | .vv => v.toInt
  | .add a b => a.denote ρ v + b.denote ρ v
  | .sub a b => a.denote ρ v - b.denote ρ v
  | .mulc k a => k * a.denote ρ v
  | .mul a b => a.denote ρ v * b.denote ρ v
  | .modc m a => a.denote ρ v % (m : Int)
  | .len x => (ρ x).len
  | .lenvv => v.len

/-- `Pred.denote ρ v p`: the proposition `p` denotes. -/
def Pred.denote (ρ : Env) (v : Val) : Pred → Prop
  | .tt => True
  | .ff => False
  | .bvar x => (ρ x).toBool = true
  | .bvv => v.toBool = true
  | .eq a b => a.denote ρ v = b.denote ρ v
  | .lt a b => a.denote ρ v < b.denote ρ v
  | .le a b => a.denote ρ v ≤ b.denote ρ v
  | .and p q => p.denote ρ v ∧ q.denote ρ v
  | .or p q => p.denote ρ v ∨ q.denote ρ v
  | .not p => ¬ p.denote ρ v

/-- Every predicate is decidable, constructively: this is what lets the
checked semantics test an annotation at run time. -/
instance Pred.decDenote (ρ : Env) (v : Val) : (p : Pred) → Decidable (p.denote ρ v)
  | .tt => isTrue trivial
  | .ff => isFalse id
  | .bvar x => inferInstanceAs (Decidable ((ρ x).toBool = true))
  | .bvv => inferInstanceAs (Decidable (v.toBool = true))
  | .eq a b => inferInstanceAs (Decidable (a.denote ρ v = b.denote ρ v))
  | .lt a b => inferInstanceAs (Decidable (a.denote ρ v < b.denote ρ v))
  | .le a b => inferInstanceAs (Decidable (a.denote ρ v ≤ b.denote ρ v))
  | .and p q =>
    @instDecidableAnd _ _ (Pred.decDenote ρ v p) (Pred.decDenote ρ v q)
  | .or p q =>
    @instDecidableOr _ _ (Pred.decDenote ρ v p) (Pred.decDenote ρ v q)
  | .not p => @instDecidableNot _ (Pred.decDenote ρ v p)

theorem Pred.denote_iff {ρ : Env} {v : Val} {p q : Pred} :
    (Pred.iff p q).denote ρ v ↔ (p.denote ρ v ↔ q.denote ρ v) := by
  simp only [Pred.iff, Pred.denote]
  cases Pred.decDenote ρ v p <;> cases Pred.decDenote ρ v q <;> simp_all

@[simp] theorem Pred.denote_ge {ρ : Env} {v : Val} {a b : ITerm} :
    (Pred.ge a b).denote ρ v ↔ b.denote ρ v ≤ a.denote ρ v := Iff.rfl

@[simp] theorem Pred.denote_gt {ρ : Env} {v : Val} {a b : ITerm} :
    (Pred.gt a b).denote ρ v ↔ b.denote ρ v < a.denote ρ v := Iff.rfl

/-- `v ∈ ⟦{ν : B | p}⟧ρ`: `v` has base type `B` (for a fixed-width type, it
is in range) and satisfies `p`. -/
def RType.denote (T : RType) (ρ : Env) (v : Val) : Prop :=
  v.hasTy T.base = true ∧ T.pred.denote ρ v

instance (T : RType) (ρ : Env) (v : Val) : Decidable (T.denote ρ v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- An entry holds in `ρ`: the variable's value is in its type, or the path
condition is true. -/
def Entry.holds (ρ : Env) : Entry → Prop
  | .bind x T => T.denote ρ (ρ x)
  | .cond p => p.denote ρ (.int 0)

instance (ρ : Env) : (e : Entry) → Decidable (e.holds ρ)
  | .bind x T => inferInstanceAs (Decidable (T.denote ρ (ρ x)))
  | .cond p => inferInstanceAs (Decidable (p.denote ρ (.int 0)))

/-- `ρ ⊨ Γ`, written `Ctx.holds ρ Γ`: every entry of `Γ` holds in `ρ`. -/
def Ctx.holds (ρ : Env) : Ctx → Prop
  | [] => True
  | e :: Γ => e.holds ρ ∧ Ctx.holds ρ Γ

instance Ctx.decHolds (ρ : Env) : (Γ : Ctx) → Decidable (Ctx.holds ρ Γ)
  | [] => isTrue trivial
  | _ :: Γ => @instDecidableAnd _ _ inferInstance (Ctx.decHolds ρ Γ)

/-! ## Evaluation -/

def Atom.eval (ρ : Env) : Atom → Val
  | .var x => ρ x
  | .int n => .int n
  | .bool b => .bool b

/-- Primitive operations. `none` means the operation went wrong. Division
truncates toward zero (`Int.tdiv`), as machine division does. -/
def BinOp.eval : BinOp → Val → Val → Option Val
  | .add, .int a, .int b => some (.int (a + b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .div, .int a, .int b => if b = 0 then none else some (.int (a.tdiv b))
  | .eq, .int a, .int b => some (.bool (decide (a = b)))
  | .lt, .int a, .int b => some (.bool (decide (a < b)))
  | .le, .int a, .int b => some (.bool (decide (a ≤ b)))
  | _, _, _ => none

/-! ### Fixed-width arithmetic

Goose's unsigned arithmetic wraps modulo `2^n` in every build. Signed
overflow aborts in a debug build and wraps in a release build; division by
zero and `MIN / -1` abort in every build (reference.md, "Overflow").

λG has the two builds as two evaluators. The checked semantics (`Expr.eval`)
is the debug build: a signed result out of range goes wrong, as division
by zero does, so the typing rules have to prove it in range. The erased
semantics (`UExpr.eval`, Goose/Core/Erasure.lean) is the release build, the
one that is shipped: signed arithmetic wraps. Wherever the checked
operation does not go wrong the two agree (`IntTy.evalOp_unchecked`), so
in a well-typed program they never differ (`erasure`). -/

/-- Wrap-around to the type's range: `x mod 2^n` for an unsigned type, and
for a signed one the value in `[MIN, MAX]` congruent to `x` mod `2^n`. -/
def IntTy.wrap (k : IntTy) (x : Int) : Int :=
  if k.signed then (x - k.min) % (k.modulus : Int) + k.min else x % (k.modulus : Int)

/-- What the machine gives for an arithmetic result whose exact value is `x`.
Unsigned: `x mod 2^n`. Signed and in range: `x`. Signed and out of range:
going wrong in the checked (debug) semantics, the wrapped value in the
unchecked (release) one. -/
def IntTy.fit (checked : Bool) (k : IntTy) (x : Int) : Option Val :=
  if k.signed then
    if k.min ≤ x ∧ x ≤ k.max then some (.int x)
    else if checked then none else some (.int (k.wrap x))
  else some (.int (x % (k.modulus : Int)))

/-- A primitive on the fixed-width type `k`. Division truncates toward zero
and fails on a zero divisor and, signed, on `MIN / -1`, in both builds.
Comparisons are those of the integers. -/
def IntTy.evalOp (checked : Bool) (k : IntTy) : BinOp → Val → Val → Option Val
  | .add, .int a, .int b => k.fit checked (a + b)
  | .sub, .int a, .int b => k.fit checked (a - b)
  | .mul, .int a, .int b => k.fit checked (a * b)
  | .div, .int a, .int b =>
    if b = 0 then none
    else if k.signed ∧ a = k.min ∧ b = -1 then none
    else k.fit checked (a.tdiv b)
  | .eq, .int a, .int b => some (.bool (decide (a = b)))
  | .lt, .int a, .int b => some (.bool (decide (a < b)))
  | .le, .int a, .int b => some (.bool (decide (a ≤ b)))
  | _, _, _ => none

/-- `len a`: the length of a slice; `none` on anything else. -/
def Val.length? : Val → Option Val
  | .slice xs => some (.int xs.length)
  | _ => none

/-- `a[i]`: the `i`-th element of a slice. `none` when `i` is out of bounds
(`i < 0` or `len a ≤ i`), or on the wrong kind of value. -/
def Val.index : Val → Val → Option Val
  | .slice xs, .int n =>
    if h : 0 ≤ n ∧ n.toNat < xs.length then some (.int xs[n.toNat]) else none
  | _, _ => none

/-- The outcome of an evaluation: a value; an abort, at a failed checked
cast; or going wrong. Soundness rules out only the last. -/
inductive Res where
  | val (v : Val)
  | abort
  | wrong
  deriving DecidableEq, Repr

/-- A primitive's result: `none` is going wrong. -/
def Res.ofOption : Option Val → Res
  | some v => .val v
  | none => .wrong

/-- `r ∈ ⟦T⟧ρ`, for outcomes: a value of type `T`, or an abort. -/
def Res.inTy (T : RType) (ρ : Env) : Res → Prop
  | .val v => T.denote ρ v
  | .abort => True
  | .wrong => False

/-- Semantic function environments: what each defined function computes. -/
abbrev FEnv := FName → Option (List Val → Res)

def FEnv.call (φ : FEnv) (f : FName) (vs : List Val) : Res :=
  match φ f with
  | some g => g vs
  | none => .wrong

def FEnv.set (φ : FEnv) (f : FName) (g : List Val → Res) : FEnv :=
  fun h => if h = f then some g else φ h

/-- Association-list lookup with a default; the first match wins. -/
def lookupD {β : Type} (d : β) : List (Var × β) → Var → β
  | [], _ => d
  | (x, b) :: l, y => if y = x then b else lookupD d l y

/-- The environment a function body starts in: each parameter bound to its
argument, every other variable to `0`. -/
def bindArgs (xs : List Var) (vs : List Val) : Env := lookupD (.int 0) (xs.zip vs)

/-- The checked cast `v as T`: `v` if it is in `⟦T⟧ρ`, an abort otherwise. -/
def castTo (T : RType) (ρ : Env) (v : Val) : Res :=
  if T.denote ρ v then .val v else .abort

/-- The checked big-step semantics of annotated expressions. -/
def Expr.eval (φ : FEnv) (ρ : Env) : Expr → Res
  | .atom a => .val (a.eval ρ)
  | .binop op a b => .ofOption (op.eval (a.eval ρ) (b.eval ρ))
  | .wbinop k op a b => .ofOption (k.evalOp true op (a.eval ρ) (b.eval ρ))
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
  | .ann e T =>
    match e.eval φ ρ with
    | .val v => if T.denote ρ v then .val v else .wrong
    | .abort => .abort
    | .wrong => .wrong
  | .call f args => φ.call f (args.map (Atom.eval ρ))
  | .len a => .ofOption (a.eval ρ).length?
  | .index a i => .ofOption ((a.eval ρ).index (i.eval ρ))
  | .cast a T => castTo T ρ (a.eval ρ)

/-- A function's checked semantics: check the arity and the parameter
refinements, run the body, check the result refinement. An abort in the
body is the call's outcome. -/
def FnDef.run (φ : FEnv) (d : FnDef) (vs : List Val) : Res :=
  let ρ := bindArgs (d.params.map Prod.fst) vs
  if vs.length = d.params.length ∧ Ctx.holds ρ d.sig.ctx then
    match d.body.eval φ ρ with
    | .val v => if d.ret.denote ρ v then .val v else .wrong
    | .abort => .abort
    | .wrong => .wrong
  else .wrong

/-- The function environment of a program. Each function sees only the
functions defined before it. -/
def progEnv : Program → FEnv
  | [] => fun _ => none
  | (f, d) :: P => (progEnv P).set f (d.run (progEnv P))

end Goose.Core
