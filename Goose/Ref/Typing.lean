import Goose.Ref.Semantics

/-!
# λG with a store: typing

The judgement `STy Δ₀ P d Ψ Γ s Ψ' Γ'`: in function `d` of program `P`
(with λG's pure signatures `Δ₀`), statement `s` takes the kinds `Ψ` and the
refinement context `Γ` to `Ψ'` and `Γ'`. It is flow-sensitive: `Γ` is about
the *current* view of each variable, and a statement that changes views
changes `Γ`.

**Mutation opens generations.** A write that may change a variable's view
renames the variable, in `Γ`, to a fresh *ghost* name (`Ctx.rename`): every
fact `Γ` had about the variable is now about its old value, which is what
the ghost stands for. Then the rule says what it knows of the new value: an
assignment `x = a` that `x = a`; a `push` that `len x = len x₀ + 1` and that
no affected array shrank (`len z₀ ≤ len z`, a *bridge*); a `pop` the
reverse. This is the bounds-check analysis's design (`src/bce.h:17-27`): a
kill opens a new generation, facts stay true of the pinned old value, and
growth bridges the generations. Ghosts are never bound at run time: the
state typing quantifies over them existentially.

**Which variables a write may affect** comes from their roots and kinds.
A write through `x` (roots `R`) may change the view of `z` unless every
root of `z` is apart from every root of `R` (`rootsApart`), or `z` is of
another kind: a reference reaches only storage of its own type (spec
§10.5, "Types"). The rule takes the affected variables as a list `A` with
a premise that it covers all of them (`Covers`). An element write
`x[i] = v` affects no refinement at all: λG's logic sees a slice only
through `len`.

**Loops** carry an invariant, a context over program variables (so the
checked semantics can test it); **calls** check the arguments against the
callee's parameter refinements, as λG's calls do, and afterwards rename
what the callee may have written: what a reference argument of a mode
other than `keep` may reach, and the arrays a global or a parameter may be
when the callee's global mode is not `keep`. If the callee only grows
(`grow` everywhere), the renamed arrays keep a bridge.

Validity and subtyping stay semantic, λG's `Valid` and `Sub`; `CtxLE` is
the consequence rule's entailment, with ghosts existential.
-/

namespace Goose.Ref

open Goose.Core

/-! ## Names -/

/-- A variable atom names a program variable in scope (so its run-time
value is its view). -/
def _root_.Goose.Core.Atom.inDom (Ψ : KCtx) : Atom → Prop
  | .var x => (Ψ x).isSome = true
  | _ => True

def _root_.Goose.Core.Atom.fvs : Atom → List Var
  | .var x => [x]
  | _ => []

/-- The free variables of a λG expression, annotations and casts included:
everything its checked evaluation reads. -/
def _root_.Goose.Core.Expr.fvs : Expr → List Var
  | .atom a => a.fvs
  | .binop _ a b => a.fvs ++ b.fvs
  | .wbinop _ _ a b => a.fvs ++ b.fvs
  | .let_ x e₁ e₂ => e₁.fvs ++ e₂.fvs.filter (fun y => decide (y ≠ x))
  | .ite c e₁ e₂ => c.fvs ++ e₁.fvs ++ e₂.fvs
  | .guard c e₁ e₂ => c.fvs ++ e₁.fvs ++ e₂.fvs
  | .ann e T => e.fvs ++ T.fv
  | .call _ args => args.flatMap Atom.fvs
  | .len a => a.fvs
  | .index a i => a.fvs ++ i.fvs
  | .cast a T => a.fvs ++ T.fv

/-- `x` is fresh: not in scope, not mentioned by `Γ`, not a parameter. -/
def Fresh (Ψ : KCtx) (Γ : Ctx) (d : FnDef) (x : Var) : Prop :=
  Ψ x = none ∧ x ∉ Ctx.fv Γ ∧ x ∉ d.pnames

/-- No variable in scope is rooted at slot `s`: allocating it disturbs no
view. -/
def SlotFree (Ψ : KCtx) (s : Nat) : Prop := ∀ z i, Ψ z = some i → Root.local s ∉ i.roots

/-- The base types a cell, a `let` or a result may have: not a slice. -/
def _root_.Goose.Core.BaseTy.isScalar : BaseTy → Bool
  | .slice => false
  | _ => true

/-! ## Renaming to ghosts -/

/-- A variable's name after renaming: its ghost if `A` renames it. -/
def gh (A : List (Var × Var)) (z : Var) : Var := lookupD z A z

def renameσ (A : List (Var × Var)) : Var → Atom := fun z => .var (gh A z)

def _root_.Goose.Core.Atom.rename (A : List (Var × Var)) (a : Atom) : Atom := match a with
  | .var z => .var (gh A z)
  | a => a

def _root_.Goose.Core.Entry.rename (A : List (Var × Var)) : Entry → Entry
  | .bind z T => .bind (gh A z) (T.subst (renameσ A))
  | .cond p => .cond (p.subst (renameσ A))

/-- `Γ` with the variables of `A` renamed to their ghosts. -/
def _root_.Goose.Core.Ctx.rename (A : List (Var × Var)) (Γ : Ctx) : Ctx := Γ.map (Entry.rename A)

/-- The base type of a variable's view, from its kind. -/
def kbase (Ψ : KCtx) (z : Var) : BaseTy := ((Ψ z).map fun i => i.kind.base).getD .int

/-- After renaming, each renamed variable has its kind's base type and
nothing more. -/
def rebinds (Ψ : KCtx) (A : List (Var × Var)) : Ctx :=
  A.map fun p => .bind p.1 (.plain (kbase Ψ p.1))

/-- Bridges after growth: no renamed array is shorter than it was. -/
def growBridges (A : List (Var × Var)) : Ctx := A.map fun p => .cond (.le (.len p.2) (.len p.1))

/-- Bridges after a shrink: no renamed array is longer than it was. -/
def shrinkBridges (A : List (Var × Var)) : Ctx := A.map fun p => .cond (.le (.len p.1) (.len p.2))

/-- `A` renames every variable in scope that satisfies `P`. -/
def Covers (Ψ : KCtx) (A : List (Var × Var)) (P : VInfo → Prop) : Prop :=
  ∀ z i, Ψ z = some i → P i → z ∈ A.map Prod.fst

/-- The renaming is well formed: distinct variables, each a reference in
scope, renamed to distinct ghosts that are fresh. -/
structure GhostsOK (Ψ : KCtx) (Γ : Ctx) (pn : List Var) (A : List (Var × Var)) : Prop where
  fst_nodup : (A.map Prod.fst).Nodup
  snd_nodup : (A.map Prod.snd).Nodup
  ref : ∀ p ∈ A, ∃ i, Ψ p.1 = some i ∧ i.kind ≠ .val
  fresh : ∀ p ∈ A, Ψ p.2 = none ∧ p.2 ∉ Ctx.fv Γ ∧ p.2 ∉ pn ∧ p.2 ∉ A.map Prod.fst

/-! ## Consequence -/

/-- `(Ψ, Γ)` entails `(Ψ', Γ')`: `Ψ'` keeps fewer variables, of the same
kinds, with more roots (a merged value); and every valuation that satisfies
`Γ` agrees, on the variables `Ψ'` keeps, with one that satisfies `Γ'`
(the others, ghosts included, are existential). -/
structure CtxLE (Ψ : KCtx) (Γ : Ctx) (Ψ' : KCtx) (Γ' : Ctx) : Prop where
  dom : ∀ z i', Ψ' z = some i' →
    ∃ i, Ψ z = some i ∧ i.kind = i'.kind ∧ i.rebind = i'.rebind ∧ ∀ r ∈ i.roots, r ∈ i'.roots
  ent : ∀ ρ, Ctx.holds ρ Γ → ∃ ρ', (∀ z, (Ψ' z).isSome = true → ρ' z = ρ z) ∧ Ctx.holds ρ' Γ'

/-! ## Calls -/

def Arg.rename (A : List (Var × Var)) : Arg → Arg
  | .val a => .val (a.rename A)
  | .ref y => .ref y

/-- An argument meets its parameter. A value: an atom of the parameter's
base type, in its refinement. A reference: a variable of the parameter's
kind, in its refinement, through whose roots the caller may write as the
parameter's mode allows. -/
def ArgOK (Ψ : KCtx) (Γ : Ctx) (fr : FnDef) (σ : Var → Atom) : Arg → Param → Prop
  | .val a, p => p.kind = .val ∧ a.inDom Ψ ∧ AtomTy Γ a p.ty.base ∧
      Sub Γ (selfTy p.ty.base a) (p.ty.subst σ)
  | .ref y, p => ∃ i, Ψ y = some i ∧ i.kind = p.kind ∧ p.kind ≠ .val ∧
      i.roots.all (Root.permits fr.modes fr.gmode p.mode) = true ∧
      Sub Γ (selfTy p.kind.base (.var y)) (p.ty.subst σ)

def ArgsOK (Ψ : KCtx) (Γ : Ctx) (fr : FnDef) (σ : Var → Atom) : List Arg → List Param → Prop
  | [], [] => True
  | a :: as, p :: ps => ArgOK Ψ Γ fr σ a p ∧ ArgsOK Ψ Γ fr σ as ps
  | _, _ => False

/-- A variable whose view a call of `d` with `args` may change: one that
may share storage with a reference argument of a mode other than `keep`
(same kind, roots not apart), or, if `d` may write globals, an array that
may be a global (rooted at a global or at a parameter, which a caller may
have given a global). -/
def mayWrite (Ψ : KCtx) (d : FnDef) (args : List Arg) (i : VInfo) : Prop :=
  (∃ k y j, args[k]? = some (.ref y) ∧ Ψ y = some j ∧ j.kind = i.kind ∧ d.modes k ≠ .keep ∧
      rootsApart i.roots j.roots = false) ∨
  (d.gmode ≠ .keep ∧ i.kind = .arr ∧ ∃ r ∈ i.roots, ∀ s, r ≠ .local s)

/-- The callee only grows: no cell write and no shrink anywhere. -/
def FnDef.growOnly (d : FnDef) : Bool := d.gmode.le .grow && d.params.all fun p => p.mode.le .grow

def callBridges (d : FnDef) (A : List (Var × Var)) : Ctx := if d.growOnly then growBridges A else []

def Root.sroot : Root → Goose.Noalias.SRoot
  | .local s => .local s
  | .param k => .param k
  | .glob g => .glob g

/-- The noalias placement of an argument (Goose/Noalias/Model.lean's
`SRoot`): a reference with one root is placed at it, one with several is
`other`; a value holds no pointer and is placed as `static`, with a
placeholder view. -/
def placeArg (Ψ : KCtx) : Arg → Goose.Noalias.SRoot
  | .val _ => .static
  | .ref y => match Ψ y with
    | some i => match i.roots with
      | [r] => r.sroot
      | _ => .other
    | none => .other

/-! ## The judgement -/

/-- `STy Δ₀ P fr Ψ Γ s Ψ' Γ'`, in function `fr`. -/
inductive STy (Δ₀ : Sigs) (P : Prog) (fr : FnDef) : KCtx → Ctx → Stmt → KCtx → Ctx → Prop where
  | skip {Ψ Γ} : STy Δ₀ P fr Ψ Γ .skip Ψ Γ
  | seq {Ψ Γ s t Ψ₁ Γ₁ Ψ₂ Γ₂} :
      STy Δ₀ P fr Ψ Γ s Ψ₁ Γ₁ → STy Δ₀ P fr Ψ₁ Γ₁ t Ψ₂ Γ₂ → STy Δ₀ P fr Ψ Γ (.seq s t) Ψ₂ Γ₂
  /-- Consequence: strengthen before, weaken after. -/
  | conseq {Ψ Γ s Ψ₁ Γ₁ Ψ₂ Γ₂ Ψ₃ Γ₃} :
      CtxLE Ψ Γ Ψ₁ Γ₁ → STy Δ₀ P fr Ψ₁ Γ₁ s Ψ₂ Γ₂ → CtxLE Ψ₂ Γ₂ Ψ₃ Γ₃ → STy Δ₀ P fr Ψ Γ s Ψ₃ Γ₃
  /-- `let x = e`: λG's rule, for a scalar. -/
  | let_ {Ψ Γ x e T} :
      Fresh Ψ Γ fr x → HasType Δ₀ Γ e T → T.base.isScalar = true → x ∉ T.fv →
      (∀ z ∈ e.fvs, (Ψ z).isSome = true) →
      STy Δ₀ P fr Ψ Γ (.let_ x e) (Ψ.set x .plain) (.bind x T :: Γ)
  | varCell {Ψ Γ x sl B a} :
      Fresh Ψ Γ fr x → SlotFree Ψ sl → B.isScalar = true → AtomTy Γ a B → a.inDom Ψ →
      STy Δ₀ P fr Ψ Γ (.varCell x sl B a) (Ψ.set x ⟨.cell B, [.local sl], false⟩)
        (.bind x (selfTy B a) :: Γ)
  | varArr {Ψ Γ x sl} :
      Fresh Ψ Γ fr x → SlotFree Ψ sl →
      STy Δ₀ P fr Ψ Γ (.varArr x sl) (Ψ.set x ⟨.arr, [.local sl], false⟩)
        (.bind x ⟨.slice, .eq .lenvv (.const 0)⟩ :: Γ)
  | glob {Ψ Γ x g} :
      Fresh Ψ Γ fr x →
      STy Δ₀ P fr Ψ Γ (.glob x g) (Ψ.set x ⟨.arr, [.glob g], false⟩) (.bind x (.plain .slice) :: Γ)
  /-- `let x .= y` / `var x .= y`: `x` names what `y` names, with its roots. -/
  | bindRef {Ψ Γ x y rb i} :
      Fresh Ψ Γ fr x → Ψ y = some i → i.kind ≠ .val →
      STy Δ₀ P fr Ψ Γ (.bindRef x y rb) (Ψ.set x ⟨i.kind, i.roots, rb⟩)
        (.bind x (selfTy i.kind.base (.var y)) :: Γ)
  /-- `x .= y`: only `x`'s view changes; it takes `y`'s roots. A parameter
  is a `let` binding and is never rebound (spec §7.1). -/
  | rebind {Ψ Γ x y x₀ k R R' rb'} :
      Ψ x = some ⟨k, R, true⟩ → Ψ y = some ⟨k, R', rb'⟩ → k ≠ .val → x ∉ fr.pnames →
      GhostsOK Ψ Γ fr.pnames [(x, x₀)] →
      STy Δ₀ P fr Ψ Γ (.rebind x y) (Ψ.set x ⟨k, R', true⟩)
        (.bind x (selfTy k.base ((Atom.var y).rename [(x, x₀)])) :: Ctx.rename [(x, x₀)] Γ)
  /-- `x = a`, a strong update of the cell `x` refers to. -/
  | assign {Ψ Γ x a B R rb A} :
      Ψ x = some ⟨.cell B, R, rb⟩ → R.all (Root.permits fr.modes fr.gmode .any) = true →
      AtomTy Γ a B → a.inDom Ψ → x ∈ A.map Prod.fst →
      Covers Ψ A (fun i => i.kind = .cell B ∧ rootsApart i.roots R = false) →
      GhostsOK Ψ Γ fr.pnames A →
      STy Δ₀ P fr Ψ Γ (.assign x a) Ψ (.bind x (selfTy B (a.rename A)) :: rebinds Ψ A ++ Ctx.rename A Γ)
  /-- `x[i] = a`: the index is proved in bounds; no refinement changes. -/
  | store {Ψ Γ x i a R rb Bi} :
      Ψ x = some ⟨.arr, R, rb⟩ → R.all (Root.permits fr.modes fr.gmode .grow) = true →
      AtomTy Γ i Bi → Bi.isNum = true → i.inDom Ψ → AtomTy Γ a .int → a.inDom Ψ →
      Valid Γ (inBounds (.var x) i) →
      STy Δ₀ P fr Ψ Γ (.store x i a) Ψ Γ
  /-- `x.push(a)`: `x` is one longer; no array it may share storage with is
  shorter. -/
  | push {Ψ Γ x a R rb A} :
      Ψ x = some ⟨.arr, R, rb⟩ → R.all (Root.permits fr.modes fr.gmode .grow) = true →
      AtomTy Γ a .int → a.inDom Ψ → x ∈ A.map Prod.fst →
      Covers Ψ A (fun i => i.kind = .arr ∧ rootsApart i.roots R = false) →
      GhostsOK Ψ Γ fr.pnames A →
      STy Δ₀ P fr Ψ Γ (.push x a) Ψ
        (.cond (.eq (.len x) (.add (.len (gh A x)) (.const 1))) :: growBridges A ++ rebinds Ψ A ++
          Ctx.rename A Γ)
  /-- `let y = x.pop()`: `x` is proved non-empty, and is one shorter. -/
  | pop {Ψ Γ y x R rb A} :
      Ψ x = some ⟨.arr, R, rb⟩ → R.all (Root.permits fr.modes fr.gmode .any) = true →
      Valid Γ (.lt (.const 0) (.len x)) → Fresh Ψ Γ fr y → y ∉ A.map Prod.snd →
      x ∈ A.map Prod.fst →
      Covers Ψ A (fun i => i.kind = .arr ∧ rootsApart i.roots R = false) →
      GhostsOK Ψ Γ fr.pnames A →
      STy Δ₀ P fr Ψ Γ (.pop y x) (Ψ.set y .plain)
        (.bind y (.plain .int) :: .cond (.eq (.add (.len x) (.const 1)) (.len (gh A x))) ::
          shrinkBridges A ++ rebinds Ψ A ++ Ctx.rename A Γ)
  | ite {Ψ Γ c s t Ψ' Γ'} :
      AtomTy Γ c .bool → c.inDom Ψ →
      STy Δ₀ P fr Ψ (.cond c.pred :: Γ) s Ψ' Γ' → STy Δ₀ P fr Ψ (.cond (.not c.pred) :: Γ) t Ψ' Γ' →
      STy Δ₀ P fr Ψ Γ (.ite c s t) Ψ' Γ'
  /-- `while e { body }` with invariant `I`: `I` holds on entry (it is the
  rule's context), the body keeps it, and the loop leaves with the test
  false. -/
  | loop {Ψ I t e T body} :
      Fresh Ψ I fr t → HasType Δ₀ I e T → T.base = .bool → t ∉ T.fv →
      (∀ z ∈ e.fvs, (Ψ z).isSome = true) → (∀ z ∈ Ctx.fv I, (Ψ z).isSome = true) →
      STy Δ₀ P fr (Ψ.set t .plain) (.cond (.bvar t) :: .bind t T :: I) body Ψ I →
      STy Δ₀ P fr Ψ I (.loop t e I body) (Ψ.set t .plain) (.cond (.not (.bvar t)) :: .bind t T :: I)
  /-- `let x = f(args)`. -/
  | call {Ψ Γ x f args site d A} :
      P f = some d → ArgsOK Ψ Γ fr (substOf d.pnames (args.map Arg.atom)) args d.params →
      d.gmode.le fr.gmode = true → Fresh Ψ Γ fr x → x ∉ A.map Prod.snd →
      Covers Ψ A (fun i => i.kind ≠ .val ∧ mayWrite Ψ d args i) →
      GhostsOK Ψ Γ fr.pnames A → site = args.map (placeArg Ψ) →
      STy Δ₀ P fr Ψ Γ (.call x f args site) (Ψ.set x .plain)
        (.bind x (d.ret.subst (substOf d.pnames (args.map fun a => (a.rename A).atom))) ::
          callBridges d A ++ rebinds Ψ A ++ Ctx.rename A Γ)

/-! ## Functions and programs -/

/-- What the body must leave: the parameters still in scope, the result
atom in scope, and the result in the result refinement. Semantic, as
`Valid` is; `RetOK.of_sub` gives it from a subtyping. -/
def RetOK (d : FnDef) (Ψ : KCtx) (Γ : Ctx) : Prop :=
  (∀ p ∈ d.pnames, (Ψ p).isSome = true) ∧ (∀ z ∈ d.ret.fv, (Ψ z).isSome = true) ∧
    d.res.inDom Ψ ∧ ∀ ρ, Ctx.holds ρ Γ → d.ret.denote ρ (d.res.eval ρ)

/-- A continuation typed to the function's end. -/
inductive CodeOK (Δ₀ : Sigs) (P : Prog) (fr : FnDef) : KCtx → Ctx → List Stmt → Prop where
  | nil {Ψ Γ} : RetOK fr Ψ Γ → CodeOK Δ₀ P fr Ψ Γ []
  | cons {Ψ Γ s Ψ' Γ' k} : STy Δ₀ P fr Ψ Γ s Ψ' Γ' → CodeOK Δ₀ P fr Ψ' Γ' k → CodeOK Δ₀ P fr Ψ Γ (s :: k)

/-- The kinds of a function's parameters at entry: a reference parameter
`k` is rooted at `param k`; none may be rebound. -/
def initK : List Param → Nat → KCtx
  | [], _ => fun _ => none
  | p :: ps, k => fun z =>
    if z = p.name then some ⟨p.kind, if p.kind = .val then [] else [.param k], false⟩
    else initK ps (k + 1) z

/-- A parameter is well formed: a value parameter has a scalar refinement;
a reference parameter's refinement is about its kind's view; a cell is of a
scalar type. -/
def Param.wf (p : Param) : Prop :=
  (p.kind = .val → p.ty.base.isScalar = true) ∧ (p.kind ≠ .val → p.ty.base = p.kind.base) ∧
    (∀ B, p.kind = .cell B → B.isScalar = true)

/-- A well-typed function: distinct, well-formed parameters; a signature
that mentions only parameters; a scalar result; and a body typed from the
parameters to a state that meets the result refinement. -/
structure FnOK (Δ₀ : Sigs) (P : Prog) (d : FnDef) : Prop where
  nodup : d.pnames.Nodup
  wf : ∀ p ∈ d.params, p.wf
  sig_fv : ∀ p ∈ d.params, ∀ z ∈ p.ty.fv, z ∈ d.pnames
  ret_fv : ∀ z ∈ d.ret.fv, z ∈ d.pnames
  ret_scalar : d.ret.base.isScalar = true
  body : CodeOK Δ₀ P d (initK d.params 0) d.sigCtx [d.body]

/-- Every function of the program is well typed. -/
def ProgOK (Δ₀ : Sigs) (P : Prog) : Prop := ∀ f d, P f = some d → FnOK Δ₀ P d

end Goose.Ref
