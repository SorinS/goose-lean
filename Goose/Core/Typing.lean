import Goose.Core.Semantics

/-!
# λG: typing

The judgement `HasType Δ Γ e T`, written `Δ; Γ ⊢ e : T`.

* `Γ` holds variable bindings `x : {ν : B | p}` and the path conditions
  that `if` and `guard` add.
* Subtyping is semantic: `Γ ⊢ {ν:B | p} <: {ν:B | q}` holds iff
  `⟦Γ⟧ ∧ p ⇒ q` is valid, that is, true in every environment that satisfies
  `Γ`. Lean's own logic plays the part of the SMT solver; for the QF-LIA
  fragment, `omega` decides such goals with kernel-checked proofs.
* The rules are declarative, with a subsumption rule, as in λ_RF.
* `len` is a measure: `len a : {ν:int | ν = len a}`, and indexing `a[i]`
  carries the obligation `Γ ⊨ 0 ≤ i ∧ i < len a`, as division carries
  `b ≠ 0`.
* Goose's index type `u32 in a` is the refinement `{ν:u32 | 0 ≤ ν ∧ ν < len a}`
  (`RType.idx`); its base type gives it the upper bound `ν < 2^32`. The
  checked cast `a as T` has type `T` with no obligation: its run-time test
  is the proof, and it aborts where the test fails.
* Fixed-width arithmetic (`wbinop`) follows goose-spring's spec §8: a signed
  `+ - * /` carries the obligation `MIN ≤ result ≤ MAX` (option (a)), so a
  well-typed program has no signed overflow; an unsigned one wraps, and its
  result refinement is about the wrapped value, `ν = (x + y) mod 2^n`
  (option (b)).
-/

namespace Goose.Core

/-- The logic term for an integer atom (a boolean literal reads as `0`). -/
def Atom.term : Atom → ITerm
  | .var x => .var x
  | .int n => .const n
  | .bool _ => .const 0

/-- The logic predicate for a boolean atom (an integer literal reads as
`false`). -/
def Atom.pred : Atom → Pred
  | .var x => .bvar x
  | .bool b => if b then .tt else .ff
  | .int _ => .ff

/-- The logic term for the length of a slice atom. Only variables can be
slices; a literal's length reads as `0`, as `Val.len` reads it. -/
def Atom.lenTerm : Atom → ITerm
  | .var x => .len x
  | .int _ => .const 0
  | .bool _ => .const 0

/-- Selfification: `ν = a` for integers, `ν ↔ a` for booleans. The logic
has no equality on slices, so a slice is selfified through its measure:
`len ν = len a`. -/
def selfPred : BaseTy → Atom → Pred
  | .int, a => .eq .vv a.term
  | .word _, a => .eq .vv a.term
  | .bool, a => .iff .bvv a.pred
  | .slice, a => .eq .lenvv a.lenTerm

/-- The most precise type of an atom of base type `B`: `{ν : B | ν = a}`. -/
def selfTy (B : BaseTy) (a : Atom) : RType := ⟨B, selfPred B a⟩

/-- `Γ ⊢ a : B`: an atom has a base type. -/
inductive AtomTy (Γ : Ctx) : Atom → BaseTy → Prop where
  | var {x : Var} {T : RType} : Entry.bind x T ∈ Γ → AtomTy Γ (.var x) T.base
  | int {n : Int} : AtomTy Γ (.int n) .int
  /-- A literal has every fixed-width type whose range it is in. -/
  | word {n : Int} {k : IntTy} : (Val.int n).hasTy (.word k) = true → AtomTy Γ (.int n) (.word k)
  | bool {b : Bool} : AtomTy Γ (.bool b) .bool

/-- `Γ ⊨ p`: the closed predicate `p` holds in every environment satisfying
`Γ`. This is the verification condition. -/
def Valid (Γ : Ctx) (p : Pred) : Prop :=
  ∀ ρ, Ctx.holds ρ Γ → p.denote ρ (.int 0)

/-- `Γ ⊢ T₁ <: T₂`: same base type, and `⟦Γ⟧ ∧ p₁ ⇒ p₂` is valid. -/
def Sub (Γ : Ctx) (T₁ T₂ : RType) : Prop :=
  T₁.base = T₂.base ∧ ∀ ρ v, Ctx.holds ρ Γ → T₁.denote ρ v → T₂.denote ρ v

/-- The precondition of a primitive: `b ≠ 0` for division, `true` otherwise. -/
def BinOp.pre : BinOp → Atom → Atom → Pred
  | .div, _, b => .not (.eq b.term (.const 0))
  | _, _, _ => .tt

/-- The precondition of indexing `a[i]`: `0 ≤ i ∧ i < len a`. -/
def inBounds (a i : Atom) : Pred := .and (.le (.const 0) i.term) (.lt i.term a.lenTerm)

/-- Goose's index type `u32 in a`: `{ν:u32 | 0 ≤ ν ∧ ν < len a}`. Its base
type bounds it by `2^32 - 1` as well; the conversion to the base type `u32`
is subsumption. -/
def RType.idx (a : Var) : RType := ⟨.word .u32, .and (.le (.const 0) .vv) (.lt .vv (.len a))⟩

/-- The result type of a primitive, in terms of its operands. -/
def BinOp.resTy : BinOp → Atom → Atom → RType
  | .add, a, b => ⟨.int, .eq .vv (.add a.term b.term)⟩
  | .sub, a, b => ⟨.int, .eq .vv (.sub a.term b.term)⟩
  | .mul, .int k, b => ⟨.int, .eq .vv (.mulc k b.term)⟩
  | .mul, a, .int k => ⟨.int, .eq .vv (.mulc k a.term)⟩
  | .mul, _, _ => ⟨.int, .tt⟩
  | .div, _, _ => ⟨.int, .tt⟩
  | .eq, a, b => ⟨.bool, .iff .bvv (.eq a.term b.term)⟩
  | .lt, a, b => ⟨.bool, .iff .bvv (.lt a.term b.term)⟩
  | .le, a, b => ⟨.bool, .iff .bvv (.le a.term b.term)⟩

/-! ### Fixed-width primitives -/

/-- The exact product of two atoms: linear when either is a literal. -/
def mulTerm : Atom → Atom → ITerm
  | .int k, b => .mulc k b.term
  | a, .int k => .mulc k a.term
  | a, b => .mul a.term b.term

/-- `k.min ≤ t ≤ k.max`: `t` is in the range of `k`. -/
def IntTy.rangeP (k : IntTy) (t : ITerm) : Pred :=
  .and (.le (.const k.min) t) (.le t (.const k.max))

/-- The obligation that the exact result `t` does not overflow: its range
for a signed type, nothing for an unsigned one, which wraps. -/
def IntTy.noOverflow (k : IntTy) (t : ITerm) : Pred := if k.signed then k.rangeP t else .tt

/-- What a fixed-width result is, in terms of its exact value `t`: `t` itself
if signed (its obligation keeps it in range), `t mod 2^n` if unsigned. -/
def IntTy.resTerm (k : IntTy) (t : ITerm) : ITerm := if k.signed then t else .modc k.modulus t

/-- The precondition of a primitive on `k`: no signed overflow, and a
non-zero divisor. Signed division overflows only at `MIN / -1`. -/
def IntTy.pre (k : IntTy) : BinOp → Atom → Atom → Pred
  | .add, a, b => k.noOverflow (.add a.term b.term)
  | .sub, a, b => k.noOverflow (.sub a.term b.term)
  | .mul, a, b => k.noOverflow (mulTerm a b)
  | .div, a, b =>
    if k.signed then
      .and (.not (.eq b.term (.const 0)))
        (.not (.and (.eq a.term (.const k.min)) (.eq b.term (.const (-1)))))
    else .not (.eq b.term (.const 0))
  | _, _, _ => .tt

/-- The result type of a primitive on `k`. -/
def IntTy.resTy (k : IntTy) : BinOp → Atom → Atom → RType
  | .add, a, b => ⟨.word k, .eq .vv (k.resTerm (.add a.term b.term))⟩
  | .sub, a, b => ⟨.word k, .eq .vv (k.resTerm (.sub a.term b.term))⟩
  | .mul, a, b => ⟨.word k, .eq .vv (k.resTerm (mulTerm a b))⟩
  | .div, _, _ => ⟨.word k, .tt⟩
  | .eq, a, b => ⟨.bool, .iff .bvv (.eq a.term b.term)⟩
  | .lt, a, b => ⟨.bool, .iff .bvv (.lt a.term b.term)⟩
  | .le, a, b => ⟨.bool, .iff .bvv (.le a.term b.term)⟩

/-! ## Substitution of atoms for variables, for call sites -/

def ITerm.subst (σ : Var → Atom) : ITerm → ITerm
  | .const n => .const n
  | .var x => (σ x).term
  | .vv => .vv
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .mulc k a => .mulc k (a.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)
  | .modc m a => .modc m (a.subst σ)
  | .len x => (σ x).lenTerm
  | .lenvv => .lenvv

def Pred.subst (σ : Var → Atom) : Pred → Pred
  | .tt => .tt
  | .ff => .ff
  | .bvar x => (σ x).pred
  | .bvv => .bvv
  | .eq a b => .eq (a.subst σ) (b.subst σ)
  | .lt a b => .lt (a.subst σ) (b.subst σ)
  | .le a b => .le (a.subst σ) (b.subst σ)
  | .and p q => .and (p.subst σ) (q.subst σ)
  | .or p q => .or (p.subst σ) (q.subst σ)
  | .not p => .not (p.subst σ)

def RType.subst (σ : Var → Atom) (T : RType) : RType := ⟨T.base, T.pred.subst σ⟩

/-- The substitution of a call: each parameter to its argument. Any other
variable goes to `0`, as `bindArgs` does on the callee's side, so a
signature that mentions a non-parameter means the same thing on both sides. -/
def substOf (xs : List Var) (as : List Atom) : Var → Atom :=
  lookupD (.int 0) (xs.zip as)

/-- The arguments of a call meet the parameters' refinements, each
instantiated with the arguments (`T[x⃗ := a⃗]`). -/
def ArgsOk (Γ : Ctx) (σ : Var → Atom) : List Atom → List (Var × RType) → Prop
  | [], [] => True
  | a :: as, (_, T) :: ps =>
    AtomTy Γ a T.base ∧ Sub Γ (selfTy T.base a) (T.subst σ) ∧ ArgsOk Γ σ as ps
  | _, _ => False

/-- Signature environments. -/
abbrev Sigs := FName → Option Sig

/-! ## The typing judgement -/

/-- `Δ; Γ ⊢ e : T`. -/
inductive HasType (Δ : Sigs) : Ctx → Expr → RType → Prop where
  | atom {Γ a B} :
      AtomTy Γ a B →
      HasType Δ Γ (.atom a) (selfTy B a)
  | binop {Γ op a b} :
      AtomTy Γ a .int → AtomTy Γ b .int →
      Valid Γ (op.pre a b) →
      HasType Δ Γ (.binop op a b) (op.resTy a b)
  /-- A fixed-width primitive: both operands have type `k`; a signed result
  must be proved in range. -/
  | wbinop {Γ k op a b} :
      AtomTy Γ a (.word k) → AtomTy Γ b (.word k) →
      Valid Γ (k.pre op a b) →
      HasType Δ Γ (.wbinop k op a b) (k.resTy op a b)
  /-- `let`: `x` must be fresh for `Γ` and must not occur in `T₁` or `T₂`
  (the result type cannot mention the local). -/
  | let_ {Γ x e₁ e₂ T₁ T₂} :
      HasType Δ Γ e₁ T₁ →
      x ∉ Ctx.fv Γ → x ∉ T₁.fv → x ∉ T₂.fv →
      HasType Δ (.bind x T₁ :: Γ) e₂ T₂ →
      HasType Δ Γ (.let_ x e₁ e₂) T₂
  /-- `if`: the branches are typed under `c` and `¬c`. -/
  | ite {Γ c e₁ e₂ T} :
      AtomTy Γ c .bool →
      HasType Δ (.cond c.pred :: Γ) e₁ T →
      HasType Δ (.cond (.not c.pred) :: Γ) e₂ T →
      HasType Δ Γ (.ite c e₁ e₂) T
  /-- `guard c else { eElse }; rest`: the else branch, which leaves the
  block, is typed under `¬c`, and the rest of the block under `c`. -/
  | guard {Γ c eElse rest T} :
      AtomTy Γ c .bool →
      HasType Δ (.cond (.not c.pred) :: Γ) eElse T →
      HasType Δ (.cond c.pred :: Γ) rest T →
      HasType Δ Γ (.guard c eElse rest) T
  /-- Subsumption. -/
  | sub {Γ e T₁ T₂} :
      HasType Δ Γ e T₁ → Sub Γ T₁ T₂ →
      HasType Δ Γ e T₂
  /-- Ascription: the annotation must be proved. -/
  | ann {Γ e T} :
      HasType Δ Γ e T →
      HasType Δ Γ (.ann e T) T
  /-- A call: the arguments meet the instantiated parameter types, and the
  result has the instantiated result type. -/
  | call {Γ f args} {s : Sig} :
      Δ f = some s →
      (s.params.map Prod.fst).Nodup →
      ArgsOk Γ (substOf (s.params.map Prod.fst) args) args s.params →
      HasType Δ Γ (.call f args) (s.ret.subst (substOf (s.params.map Prod.fst) args))
  /-- `len a`: exactly the measure. -/
  | len {Γ a} :
      AtomTy Γ a .slice →
      HasType Δ Γ (.len a) ⟨.int, .eq .vv a.lenTerm⟩
  /-- `a[i]`: the index, of any integer type, must be proved in bounds. The
  logic says nothing about a slice's elements, so the element is a plain
  `int`. -/
  | index {Γ a i B} :
      AtomTy Γ a .slice → AtomTy Γ i B → B.isNum = true →
      Valid Γ (inBounds a i) →
      HasType Δ Γ (.index a i) (.plain .int)
  /-- The checked cast `a as T`: no obligation, since it is tested at run
  time. It casts the refinement, and between integer types the range: an
  integer is the same number in every type, and the test includes `T`'s
  range (`n as u32 in a` checks `0 ≤ n < len a` and `n < 2^32`). -/
  | cast {Γ a B T} :
      AtomTy Γ a B → (B = T.base ∨ (B.isNum = true ∧ T.base.isNum = true)) →
      HasType Δ Γ (.cast a T) T

/-! ## Programs -/

/-- The signatures of a program's functions. -/
def progSigs : Program → Sigs
  | [] => fun _ => none
  | (f, d) :: P => fun g => if g = f then some d.sig else progSigs P g

/-- A program is well typed when each function's parameter names are
distinct and its body has its declared result type, under its parameters,
against the signatures of the functions defined before it. -/
def ProgOK : Program → Prop
  | [] => True
  | (_, d) :: P =>
    ProgOK P ∧ (d.params.map Prod.fst).Nodup ∧
      HasType (progSigs P) d.sig.ctx d.body d.ret

end Goose.Core
