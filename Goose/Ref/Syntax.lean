import Goose.Core.Erasure
import Goose.Noalias.Model

/-!
# λG with a store: syntax

Phase 2, item 7. λG gains a store: locations, references to cells and to
grow-only arrays, mutable variables, element writes, `push` and `pop`,
`.=` rebinding, loops and calls that pass references. docs/references.md
has Goose's rules and the design; this file has the syntax.

**A layer on λG.** λG's expressions (`Goose.Core.Expr`) stay the pure
sublanguage. They are evaluated against a *view* of the state: a variable
that holds a reference reads as its pointee's current value, a cell's
value or an array's contents as a `Val.slice`. That is Goose's rule that
references are transparent (spec §3.8): "an expression that denotes a
reference behaves as its pointee in every value context". So λG's logic,
`Ctx.holds`, `Valid`, `Sub`, `HasType` and their theorems apply unchanged
to views, and the store layer adds statements that change what the views
are.

**Locations** are the allocations of the `noalias` model
(`Goose.Noalias.Loc`): globals, and variable `s` (a slot) of activation
`a`, activations numbered in the order they begin. A `var` declaration
allocates its slot in the current activation; a call begins a new
activation.
-/

namespace Goose.Ref

open Goose.Core

abbrev Loc := Goose.Noalias.Loc

/-- A store object: a cell holding a scalar of base type `B` (the tag never
changes, so a cell is never observed at another type), or a grow-only
array of integers, `i64[>..]`. -/
inductive Obj where
  | cell (B : BaseTy) (v : Val)
  | arr (xs : List Int)
  deriving DecidableEq, Repr

/-- The store: what each location holds. -/
abbrev Store := Loc → Option Obj

def Store.set (σ : Store) (ℓ : Loc) (o : Obj) : Store :=
  fun l => if l = ℓ then some o else σ l

/-- What a variable holds: a plain value (a `let` of a scalar, a by-value
parameter), or a reference to a location (a `var`'s own storage, a
reference variable, a reference parameter). -/
inductive RVal where
  | val (v : Val)
  | ref (ℓ : Loc)
  deriving DecidableEq, Repr

/-- The value an object stands for: a cell's value, an array's contents. -/
def Obj.view : Obj → Val
  | .cell _ v => v
  | .arr xs => .slice xs

/-- The value a variable stands for, references being transparent. A
dangling reference (which the typing rules out) reads as `0`. -/
def RVal.view (σ : Store) : RVal → Val
  | .val v => v
  | .ref ℓ => match σ ℓ with
    | some o => o.view
    | none => .int 0

/-- Run-time environments of the store layer. -/
abbrev REnv := Var → RVal

def REnv.set (ρ : REnv) (x : Var) (r : RVal) : REnv :=
  fun y => if y = x then r else ρ y

/-- **The view**: the λG environment a state presents, each variable read
through its reference. λG's expressions and refinements are evaluated in
it. -/
def viewEnv (σ : Store) (ρ : REnv) : Env := fun x => (ρ x).view σ

/-! ## Static information about variables -/

/-- What a variable is: a plain value, a cell of scalar type `B` (a `var`,
or a reference to one), or a grow-only array of integers (a `var`, or a
reference to one). -/
inductive Kind where
  | val
  | cell (B : BaseTy)
  | arr
  deriving DecidableEq, Repr

/-- The λG base type of a kind's view. -/
def Kind.base : Kind → BaseTy
  | .val => .int
  | .cell B => B
  | .arr => .slice

/-- A static root (spec §9.2): the storage a reference is exactly rooted at.
A `var`'s own slot `s` in the current activation, the storage parameter `k`
refers to, or global `g`. A reference variable that may hold several
(after `.=` to a different root, or a join) has several. -/
inductive Root where
  | local (s : Nat)
  | param (k : Nat)
  | glob (g : Nat)
  deriving DecidableEq, Repr

/-- Two roots are known to be different storage. A slot of the current
activation is apart from every other slot, from the storage of any
parameter (which existed before the activation began) and from globals;
distinct globals are apart. Two parameters are not: Goose has no aliasing
rules (spec §9.1), so a caller may pass one variable for both, or a
global for one. Only a call site's noalias rule (Goose/Noalias) knows
more, per call. -/
def Root.apart : Root → Root → Bool
  | .local s, .local t => s != t
  | .local _, .param _ => true
  | .local _, .glob _ => true
  | .param _, .local _ => true
  | .glob _, .local _ => true
  | .glob g, .glob h => g != h
  | _, _ => false

/-- Every root of one list is apart from every root of the other. -/
def rootsApart (R S : List Root) : Bool := R.all fun r => S.all fun s => r.apart s

/-- What the typing knows of a variable: its kind, its roots (for a
reference), and whether it may be rebound with `.=` (a `var` reference
variable). -/
structure VInfo where
  kind : Kind
  roots : List Root
  rebind : Bool
  deriving DecidableEq, Repr

/-- A plain value. -/
def VInfo.plain : VInfo := ⟨.val, [], false⟩

/-- The kinds of the variables in scope. -/
abbrev KCtx := Var → Option VInfo

def KCtx.set (Ψ : KCtx) (x : Var) (i : VInfo) : KCtx := fun y => if y = x then some i else Ψ y

/-- What a function may do to storage it reaches through a reference
parameter, or to globals. `keep`: nothing; `grow`: write elements and
`push` (an array's length only grows, a cell is unchanged); `any`: also
write cells and `pop`. Goose infers this (its effect summaries, spec
§10.5); a signature here states it. -/
inductive Mode where
  | keep
  | grow
  | any
  deriving DecidableEq, Repr

def Mode.rank : Mode → Nat
  | .keep => 0
  | .grow => 1
  | .any => 2

def Mode.le (m n : Mode) : Bool := m.rank ≤ n.rank

def Mode.max (m n : Mode) : Mode := if m.rank ≤ n.rank then n else m

/-- Whether a write of mode `m` through root `r` is allowed in a function
whose parameter `k` has mode `modes k` and whose global mode is `gmode`:
its own slots it may write as it likes. -/
def Root.permits (modes : Nat → Mode) (gmode : Mode) (m : Mode) : Root → Bool
  | .local _ => true
  | .param k => m.le (modes k)
  | .glob _ => m.le gmode

/-! ## Statements, functions, programs -/

/-- A call's argument: a value (an atom, copied), or a variable whose
reference the parameter binds (`fn inc(n: i64&)` called as `inc(n)`). -/
inductive Arg where
  | val (a : Atom)
  | ref (y : Var)
  deriving DecidableEq, Repr

/-- The atom an argument stands for in a signature's refinements. -/
def Arg.atom : Arg → Atom
  | .val a => a
  | .ref y => .var y

/-- Statements. Expressions are λG's, evaluated against the view.

* `let_ x e`: `let x = e`, a scalar.
* `varCell x s B a`: `var x: B = a`, a cell in slot `s`.
* `varArr x s`: `var x: i64[>..] = []`, an array in slot `s`.
* `glob x g`: `let x .= g` for the global array `g`.
* `bindRef x y rb`: `let x .= y` (`var x .= y` when `rb`).
* `rebind x y`: `x .= y`.
* `assign x a`: `x = a`, a write to the cell `x` refers to.
* `store x i a`: `x[i] = a`.
* `push x a`: `x.push(a)`.
* `pop y x`: `let y = x.pop()`.
* `ite c s t`: `if c { s } else { t }`.
* `loop t e inv body`: `while e { body }`, with the invariant `inv` (an
  annotation over program variables, checked by the checked semantics);
  each test binds its value to `t`.
* `call x f args site`: `let x = f(args)`. `site` is the compiler's
  placement of the pointer arguments (`Goose.Noalias.SRoot`), an
  annotation the typing checks against the roots; the semantics only
  records it. -/
inductive Stmt where
  | skip
  | seq (s t : Stmt)
  | let_ (x : Var) (e : Expr)
  | varCell (x : Var) (s : Nat) (B : BaseTy) (a : Atom)
  | varArr (x : Var) (s : Nat)
  | glob (x : Var) (g : Nat)
  | bindRef (x y : Var) (rb : Bool)
  | rebind (x y : Var)
  | assign (x : Var) (a : Atom)
  | store (x : Var) (i a : Atom)
  | push (x : Var) (a : Atom)
  | pop (y x : Var)
  | ite (c : Atom) (s t : Stmt)
  | loop (t : Var) (e : Expr) (inv : Ctx) (body : Stmt)
  | call (x : Var) (f : FName) (args : List Arg) (site : List Goose.Noalias.SRoot)

/-- A parameter: its name, its kind (`val`, a reference to a cell, or a
reference to an array), its refinement (over the view, so `len p` for an
array parameter is its pointee's length) and, for a reference, its mode. -/
structure Param where
  name : Var
  kind : Kind
  ty : RType
  mode : Mode

/-- A function: parameters, its mode on globals, its result refinement, its
body, and the atom whose value it returns once the body has run. -/
structure FnDef where
  params : List Param
  gmode : Mode
  ret : RType
  body : Stmt
  res : Atom

def FnDef.pnames (d : FnDef) : List Var := d.params.map Param.name

/-- The context of the parameters' refinements. -/
def FnDef.sigCtx (d : FnDef) : Ctx := d.params.map fun p => .bind p.name p.ty

/-- Parameter `k`'s mode (`keep` past the end). -/
def FnDef.modes (d : FnDef) (k : Nat) : Mode := (d.params[k]?.map Param.mode).getD .keep

/-- Programs: functions by name. Calls may be recursive. -/
abbrev Prog := FName → Option FnDef

/-! ## Configurations -/

/-- An activation. `entry` (the store when it began) and `ok` (which of its
parameters the noalias rule accepted at its call site) are ghost data: the
semantics records them and never reads them. -/
structure Frame where
  act : Nat
  fn : FnDef
  pvals : List RVal
  ρ : REnv
  code : List Stmt
  /-- the caller's variable that receives this frame's result -/
  dest : Var
  entry : Store
  ok : Nat → Bool

/-- A configuration: the store, the next activation number, and the stack
of activations, innermost first. -/
structure Config where
  σ : Store
  next : Nat
  stack : List Frame

/-- The outcome of one step. -/
inductive Outcome where
  | next (c : Config)
  | done (v : Val)
  | abort
  | wrong

end Goose.Ref
