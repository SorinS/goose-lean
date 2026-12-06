/-!
# λG: syntax

The core calculus for Goose's refinement types, modelled on λ_RF from
Jhala and Vazou, "Refinement Types: A Tutorial" (docs/2010.07763v1.pdf).

* Base types are `int` (the unbounded integers of phase 1, still the type
  of `len` and of the logic), Goose's fixed-width integers `i8 … i64` and
  `u8 … u64` (`BaseTy.word`), `bool`, and `[]int`, slices of integers.
  Integer values are mathematical integers in every type; a fixed-width
  type's range is part of its meaning (`Val.hasTy`), not of the value.
* A refinement type `{ν : B | p}` pairs a base type with a predicate `p` of
  quantifier-free linear integer arithmetic, with `len` as an uninterpreted
  measure on slices (QF-UFLIA, as in the tutorial). The value variable `ν`
  has its own constructors (`ITerm.vv`, `ITerm.lenvv`, `Pred.bvv`), so a
  refinement type binds nothing and needs no substitution.
* Expressions are in A-normal form, as in λ_RF: the operands of primitives
  and the conditions of `if` and `guard` are atoms (a variable or a literal),
  so result refinements can name them (`ν = x + y`).
-/

namespace Goose.Core

/-- Program variables. -/
abbrev Var := String

/-- Names of top-level functions. -/
abbrev FName := String

/-- Goose's fixed-width integer types. -/
inductive IntTy where
  | i8 | i16 | i32 | i64
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

def IntTy.signed : IntTy → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | .u8 | .u16 | .u32 | .u64 => false

def IntTy.bits : IntTy → Nat
  | .i8 | .u8 => 8
  | .i16 | .u16 => 16
  | .i32 | .u32 => 32
  | .i64 | .u64 => 64

/-- `2^bits`, as a numeral, so that `omega` and `decide` see a literal. -/
def IntTy.modulus : IntTy → Nat
  | .i8 | .u8 => 256
  | .i16 | .u16 => 65536
  | .i32 | .u32 => 4294967296
  | .i64 | .u64 => 18446744073709551616

/-- The smallest value of the type: `-2^(bits-1)`, or `0` if unsigned. -/
def IntTy.min : IntTy → Int
  | .i8 => -128
  | .i16 => -32768
  | .i32 => -2147483648
  | .i64 => -9223372036854775808
  | .u8 | .u16 | .u32 | .u64 => 0

/-- The largest value of the type: `2^(bits-1) - 1`, or `2^bits - 1`. -/
def IntTy.max : IntTy → Int
  | .i8 => 127
  | .i16 => 32767
  | .i32 => 2147483647
  | .i64 => 9223372036854775807
  | .u8 => 255
  | .u16 => 65535
  | .u32 => 4294967295
  | .u64 => 18446744073709551615

inductive BaseTy where
  /-- the unbounded integers -/
  | int
  /-- a fixed-width integer type -/
  | word (k : IntTy)
  | bool
  /-- `[]int`: slices of integers -/
  | slice
  deriving DecidableEq, Repr

/-- Runtime values. Integers are mathematical integers, whatever their type:
a value of type `u32` is an `Int` between `0` and `2^32 - 1`. A slice is its
list of elements; programs read slices and index them, they do not build
them. -/
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | slice (xs : List Int)
  deriving DecidableEq, Repr

/-! ## The refinement logic -/

/-- Integer terms of the refinement logic: linear arithmetic. -/
inductive ITerm where
  | const (n : Int)
  /-- an integer program variable -/
  | var (x : Var)
  /-- the value variable `ν`, read as an integer -/
  | vv
  | add (a b : ITerm)
  | sub (a b : ITerm)
  /-- multiplication by a constant only, to stay linear -/
  | mulc (k : Int) (a : ITerm)
  /-- the product of two terms. Only a fixed-width multiplication of two
  variables produces it; VCs that contain it are outside linear arithmetic. -/
  | mul (a b : ITerm)
  /-- `a mod m`, Euclidean (in `[0, m)` for `m > 0`): unsigned arithmetic's
  wrap-around is `mod 2^n` -/
  | modc (m : Nat) (a : ITerm)
  /-- `len x`, the measure: the length of the slice variable `x` -/
  | len (x : Var)
  /-- `len ν`: the length of the value variable, read as a slice -/
  | lenvv
  deriving DecidableEq, Repr

/-- Predicates of the refinement logic (QF-LIA, with `mod` by constants,
plus boolean variables). -/
inductive Pred where
  | tt
  | ff
  /-- a boolean program variable -/
  | bvar (x : Var)
  /-- the value variable `ν`, read as a boolean -/
  | bvv
  | eq (a b : ITerm)
  | lt (a b : ITerm)
  | le (a b : ITerm)
  | and (p q : Pred)
  | or (p q : Pred)
  | not (p : Pred)
  deriving DecidableEq, Repr

/-- `p ↔ q`, derived from the primitive connectives. -/
def Pred.iff (p q : Pred) : Pred := .or (.and p q) (.and (.not p) (.not q))

/-- `a ≥ b`, derived. -/
def Pred.ge (a b : ITerm) : Pred := .le b a

/-- `a > b`, derived. -/
def Pred.gt (a b : ITerm) : Pred := .lt b a

/-- A refinement type `{ν : base | pred}`. -/
structure RType where
  base : BaseTy
  pred : Pred
  deriving DecidableEq, Repr

/-- The unrefined type `{ν : B | true}`. -/
def RType.plain (B : BaseTy) : RType := ⟨B, .tt⟩

/-! ## Programs -/

/-- Atoms: what primitives, conditions and call arguments may be. -/
inductive Atom where
  | var (x : Var)
  | int (n : Int)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Primitive operations on integers. On `int`, `div` is the one that can fail
at run time (division by zero); its typing rule carries the obligation
`b ≠ 0`. On a signed fixed-width type, `+ - * /` can also overflow, and each
carries the obligation that its result is in range. -/
inductive BinOp where
  | add
  | sub
  | mul
  | div
  | eq
  | lt
  | le
  deriving DecidableEq, Repr

/-- Annotated (source) expressions. Annotations are refinement types: the
ascription `e : T` and the signatures of the functions that `call` uses.
The cast `a as T` also names a refinement type, but it is a run-time test,
not an annotation.
`len a` and `a[i]` are the slice operations. Indexing can fail at run time
(out of bounds); its typing rule carries the obligation `0 ≤ i ∧ i < len a`. -/
inductive Expr where
  | atom (a : Atom)
  | binop (op : BinOp) (a b : Atom)
  /-- a primitive on the fixed-width type `k`: unsigned arithmetic wraps,
  signed arithmetic must not overflow -/
  | wbinop (k : IntTy) (op : BinOp) (a b : Atom)
  /-- `let x = e₁; e₂` -/
  | let_ (x : Var) (e₁ e₂ : Expr)
  /-- `if c { e₁ } else { e₂ }` -/
  | ite (c : Atom) (e₁ e₂ : Expr)
  /-- `guard c else { eElse }; rest`. The else branch leaves the block: its
  value is the value of the whole block. `rest` runs only where `c` holds. -/
  | guard (c : Atom) (eElse rest : Expr)
  /-- the ascription `e : T` -/
  | ann (e : Expr) (T : RType)
  /-- a call of a top-level, first-order function -/
  | call (f : FName) (args : List Atom)
  /-- `len a`, the length of a slice -/
  | len (a : Atom)
  /-- `a[i]`, indexing a slice -/
  | index (a i : Atom)
  /-- the checked cast `a as T`: tested at run time, and the program aborts
  if the test fails. Unlike an ascription, it is not erased. -/
  | cast (a : Atom) (T : RType)
  deriving Repr

/-- A function's refined signature. Parameter refinements and the result
refinement may mention the parameters. -/
structure Sig where
  params : List (Var × RType)
  ret : RType
  deriving Repr

/-- A top-level function definition, with its refined signature. -/
structure FnDef where
  params : List (Var × RType)
  ret : RType
  body : Expr
  deriving Repr

def FnDef.sig (d : FnDef) : Sig := ⟨d.params, d.ret⟩

/-- A program: top-level functions, newest first. A function may call only
the functions after it in the list (those defined before it), so there is
no recursion and evaluation is total. -/
abbrev Program := List (FName × FnDef)

/-! ## Typing contexts -/

/-- A context entry: a variable binding or a path condition. -/
inductive Entry where
  | bind (x : Var) (T : RType)
  | cond (p : Pred)
  deriving DecidableEq, Repr

/-- Typing contexts, innermost entry first. -/
abbrev Ctx := List Entry

/-- The context of a function body: its parameters. -/
def Sig.ctx (s : Sig) : Ctx := s.params.map fun p => .bind p.1 p.2

/-! ## Free variables -/

def ITerm.fv : ITerm → List Var
  | .const _ => []
  | .var x => [x]
  | .vv => []
  | .add a b => a.fv ++ b.fv
  | .sub a b => a.fv ++ b.fv
  | .mulc _ a => a.fv
  | .mul a b => a.fv ++ b.fv
  | .modc _ a => a.fv
  | .len x => [x]
  | .lenvv => []

def Pred.fv : Pred → List Var
  | .tt | .ff | .bvv => []
  | .bvar x => [x]
  | .eq a b | .lt a b | .le a b => a.fv ++ b.fv
  | .and p q | .or p q => p.fv ++ q.fv
  | .not p => p.fv

def RType.fv (T : RType) : List Var := T.pred.fv

/-- Every variable a context binds or mentions. -/
def Entry.fv : Entry → List Var
  | .bind x T => x :: T.fv
  | .cond p => p.fv

def Ctx.fv : Ctx → List Var
  | [] => []
  | e :: Γ => e.fv ++ Ctx.fv Γ

end Goose.Core
