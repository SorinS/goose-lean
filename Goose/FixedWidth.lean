import Goose.Core.Erasure
import Std.Tactic.BVDecide

/-!
# Fixed-width integers: worked examples

Phase 2, item 5 (goose-spring's spec §8, "Overflow matters").

1. Signed arithmetic, option (a): `a + b` on `i32` type-checks only where
   the context proves the sum in range. With a range precondition it does
   (`sum_typed`); without one, no derivation exists (`sum_rejected`). For
   the typed sum, the release build (wrapping) and the checked semantics
   (the debug build's trap) agree (`sum_release`); for the untyped one they
   differ at `MAX + MAX`, which wraps to `-2`. A `guard` is as good as a
   precondition (`incSat_typed`).
2. Unsigned arithmetic, option (b): it wraps, and refinements are about the
   wrapped value. `x + 1 == 0` when `x == MAX` (`isMax_typed`), and a
   multiplicative hash step that keeps a value odd (`mix_typed`), both by
   `omega`. The product of two odd `u32`s is odd (`oddMul_typed`): its VC is
   not linear, and `bv_decide` decides it over `BitVec 32` (`bvOddMul`).
   **`bvOddMul` is the only declaration in this repository that invokes
   `bv_decide`, and `oddMul_vc` and `oddMul_typed` the only others that
   depend on it** (`#print axioms` on them lists the auxiliary axiom
   `bvOddMul._native.bv_decide.ax_…` rather than `Lean.ofReduceBool`).
3. `u32 in a` now has its upper bound: an index is below `2^32` whatever
   `a`'s length (`idx_lt_pow32`), and the checked cast tests it
   (`cast_pow32_aborts`).
-/

namespace Goose.FixedWidth

open Goose.Core

abbrev noFns : Program := []

/-! ## 1. Signed arithmetic

```
fn sum(a: {ν:i32 | 0 ≤ ν < 2^30}, b: {ν:i32 | 0 ≤ ν < 2^30}) -> i32 { a + b }
```
-/

/-- `{ν:i32 | 0 ≤ ν ∧ ν < 2^30}` -/
def smallTy : RType := ⟨.word .i32, .and (.le (.const 0) .vv) (.lt .vv (.const 1073741824))⟩

def sumCtx (T : RType) : Ctx := [.bind "b" T, .bind "a" T]

def sumE : Expr := .wbinop .i32 .add (.var "a") (.var "b")

/-- With the precondition, the sum's obligation `MIN ≤ a + b ≤ MAX` holds. -/
theorem sum_typed : HasType (progSigs noFns) (sumCtx smallTy) sumE (.plain (.word .i32)) := by
  refine HasType.sub
    (HasType.wbinop (AtomTy.var (T := smallTy) (by simp [sumCtx]))
      (AtomTy.var (T := smallTy) (by simp [sumCtx])) (fun ρ hρ => ?_))
    ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩
  simp [sumCtx, smallTy, Ctx.holds, Entry.holds, RType.denote, Pred.denote, ITerm.denote] at hρ
  simp only [IntTy.pre, IntTy.noOverflow, IntTy.signed, ite_true, IntTy.rangeP, Pred.denote,
    ITerm.denote, Atom.term, IntTy.min, IntTy.max]
  exact ⟨by omega, by omega⟩

/-- Without it, `a + b` has no type at all: by soundness at `a = b = MAX`,
where the checked semantics goes wrong at the overflow. -/
theorem sum_rejected (T : RType) :
    ¬ HasType (progSigs noFns) (sumCtx (.plain (.word .i32))) sumE T := by
  intro h
  have hρ : Ctx.holds (fun _ => .int 2147483647) (sumCtx (.plain (.word .i32))) := by decide
  have hs := program_soundness (P := noFns) trivial h hρ
  have : sumE.eval (progEnv noFns) (fun _ => .int 2147483647) = .wrong := by decide
  rw [this] at hs
  exact hs

/-- There the two builds differ: the debug build traps, the release build
wraps `MAX + MAX` to `-2`. -/
example : sumE.eval (progEnv noFns) (fun _ => .int 2147483647) = .wrong := by decide
example : sumE.erase.eval (uprogEnv noFns.erase) (fun _ => .int 2147483647) =
    .val (.int (-2)) := by decide

/-- For the typed sum they never differ. -/
theorem sum_release {ρ : Env} (hρ : Ctx.holds ρ (sumCtx smallTy)) :
    sumE.erase.eval (uprogEnv noFns.erase) ρ = sumE.eval (progEnv noFns) ρ :=
  release_eq_debug (P := noFns) trivial sum_typed hρ

/-! ### A guard instead of a precondition

```
let c = x < 2147483647;
guard c else { x };
x + 1
```
-/

def incSat : Expr :=
  .let_ "c" (.wbinop .i32 .lt (.var "x") (.int 2147483647))
    (.guard (.var "c") (.atom (.var "x")) (.wbinop .i32 .add (.var "x") (.int 1)))

def ltMaxTy : RType := IntTy.resTy .i32 .lt (.var "x") (.int 2147483647)

/-- A saturating increment: the guard proves `x + 1 ≤ MAX`. -/
theorem incSat_typed :
    HasType (progSigs noFns) [.bind "x" (.plain (.word .i32))] incSat (.plain (.word .i32)) := by
  apply HasType.let_ (T₁ := ltMaxTy)
  · exact HasType.wbinop (AtomTy.var (T := .plain (.word .i32)) (by simp))
      (AtomTy.word (by decide)) (fun _ _ => trivial)
  · simp [Ctx.fv, Entry.fv, RType.fv, RType.plain, Pred.fv]
  · simp [ltMaxTy, IntTy.resTy, RType.fv, Pred.iff, Atom.term, Pred.fv, ITerm.fv]
  · simp [RType.fv, RType.plain, Pred.fv]
  apply HasType.guard (AtomTy.var (T := ltMaxTy) (by simp))
  · exact HasType.sub (HasType.atom (AtomTy.var (T := .plain (.word .i32)) (by simp)))
      ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩
  refine HasType.sub
    (HasType.wbinop (AtomTy.var (T := .plain (.word .i32)) (by simp))
      (AtomTy.word (by decide)) (fun ρ hρ => ?_)) ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩
  simp [ltMaxTy, IntTy.resTy, Ctx.holds, Entry.holds, RType.denote, RType.plain, Atom.pred,
    Atom.term, Pred.denote, Pred.denote_iff, ITerm.denote] at hρ
  obtain ⟨hc, ⟨_, hiff⟩, hx⟩ := hρ
  have hlt := hiff.1 hc
  obtain ⟨n, hn, h1, _⟩ := Val.hasTy_word.1 hx
  rw [hn] at hlt
  simp only [IntTy.pre, IntTy.noOverflow, IntTy.signed, ite_true, IntTy.rangeP, Pred.denote,
    ITerm.denote, Atom.term, hn, Val.toInt_int, IntTy.min, IntTy.max] at hlt h1 ⊢
  exact ⟨by omega, by omega⟩

example : incSat.eval (progEnv noFns) (fun _ => .int 41) = .val (.int 42) := by decide
example : incSat.eval (progEnv noFns) (fun _ => .int 2147483647) = .val (.int 2147483647) := by
  decide

/-! ## 2. Unsigned arithmetic

```
fn isMax(x: {ν:u32 | ν = 4294967295}) -> {ν:bool | ν} { let y = x + 1; y == 0 }
```
-/

def maxTy : RType := ⟨.word .u32, .eq .vv (.const 4294967295)⟩

def isMax : Expr :=
  .let_ "y" (.wbinop .u32 .add (.var "x") (.int 1)) (.wbinop .u32 .eq (.var "y") (.int 0))

def yTy : RType := IntTy.resTy .u32 .add (.var "x") (.int 1)

/-- `x + 1` wraps to `0` at `MAX`, and the refinement says so. -/
theorem isMax_typed :
    HasType (progSigs noFns) [.bind "x" maxTy] isMax ⟨.bool, .bvv⟩ := by
  apply HasType.let_ (T₁ := yTy)
  · exact HasType.wbinop (AtomTy.var (T := maxTy) (by simp)) (AtomTy.word (by decide))
      (fun _ _ => trivial)
  · simp [maxTy, Ctx.fv, Entry.fv, RType.fv, Pred.fv, ITerm.fv]
  · simp [yTy, IntTy.resTy, IntTy.resTerm, IntTy.signed, RType.fv, Atom.term, Pred.fv,
      ITerm.fv]
  · simp [RType.fv, Pred.fv]
  refine HasType.sub
    (HasType.wbinop (AtomTy.var (T := yTy) (by simp)) (AtomTy.word (by decide))
      (fun _ _ => trivial)) ⟨rfl, fun ρ v hρ hv => ?_⟩
  simp [yTy, maxTy, IntTy.resTy, IntTy.resTerm, IntTy.signed, IntTy.modulus, Ctx.holds,
    Entry.holds, RType.denote, Atom.term, Pred.denote, ITerm.denote] at hρ
  simp only [IntTy.resTy, RType.denote, Atom.term] at hv
  rw [Pred.denote_iff] at hv
  simp only [Pred.denote, ITerm.denote] at hv
  refine ⟨hv.1, hv.2.2 ?_⟩
  have := hρ.1.2
  have := hρ.2.2
  omega

example : isMax.eval (progEnv noFns) (fun _ => .int 4294967295) = .val (.bool true) := by
  decide

/-! ### A hash step

```
fn mix(h: {ν:u32 | ν mod 2 = 1}) -> {ν:u32 | ν mod 2 = 1} { h * 16777619 }
```

The multiplier is FNV's 32-bit prime, which is odd, and `2^32` is even, so
the wrapped product of an odd value is odd. The VC is linear, with `mod` by
constants: `omega` decides it.
-/

/-- `{ν:u32 | ν mod 2 = 1}` -/
def oddTy : RType := ⟨.word .u32, .eq (.modc 2 .vv) (.const 1)⟩

def mixE : Expr := .wbinop .u32 .mul (.var "h") (.int 16777619)

theorem mix_typed : HasType (progSigs noFns) [.bind "h" oddTy] mixE oddTy := by
  refine HasType.sub
    (HasType.wbinop (AtomTy.var (T := oddTy) (by simp)) (AtomTy.word (by decide))
      (fun _ _ => trivial)) ⟨rfl, fun ρ v hρ hv => ?_⟩
  simp [oddTy, Ctx.holds, Entry.holds, RType.denote, Pred.denote, ITerm.denote] at hρ
  simp [IntTy.resTy, IntTy.resTerm, IntTy.signed, IntTy.modulus, mulTerm, RType.denote,
    Atom.term, Pred.denote, ITerm.denote] at hv
  refine ⟨hv.1, ?_⟩
  simp only [oddTy, Pred.denote, ITerm.denote]
  have := hρ.2
  have := hv.2
  omega

example : mixE.eval (progEnv noFns) (fun _ => .int 3) = .val (.int 50332857) := by decide
example : mixE.eval (progEnv noFns) (fun _ => .int 4294967295) =
    .val (.int 4278189677) := by decide

/-! ### A product of two variables, decided by `bv_decide`

```
fn oddMul(x: {ν:u32 | ν mod 2 = 1}, y: {ν:u32 | ν mod 2 = 1}) -> {ν:u32 | ν mod 2 = 1} { x * y }
```

The VC, `(x * y) mod 2^32 mod 2 = 1` from `x mod 2 = 1` and `y mod 2 = 1`,
is not linear, so `omega` does not decide it. Over `BitVec 32`, the
machine's own words, `bv_decide` does; `oddMul_vc` carries the fact back to
the integers the logic denotes into.
-/

/-- The VC over the machine's words, by `bv_decide`. -/
theorem bvOddMul : ∀ X Y : BitVec 32, X % 2 = 1 → Y % 2 = 1 → (X * Y) % 2 = 1 := by
  intros
  bv_decide

/-- The same VC over `Int`, as λG states it. -/
theorem oddMul_vc (x y : Int) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x % 2 = 1) (hy : y % 2 = 1) :
    x * y % 4294967296 % 2 = 1 := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy0
  have hA : BitVec.ofNat 32 a % 2 = 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_umod]
    omega
  have hB : BitVec.ofNat 32 b % 2 = 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_umod]
    omega
  have h := congrArg BitVec.toNat (bvOddMul _ _ hA hB)
  simp [BitVec.toNat_umod, BitVec.toNat_mul] at h
  have e : ((a : Int) * (b : Int)) % 4294967296 % 2 =
      (((a * b) % 4294967296 % 2 : Nat) : Int) := by
    simp [Int.natCast_mul, Int.natCast_emod]
  rw [e]
  omega

def oddMulCtx : Ctx := [.bind "y" oddTy, .bind "x" oddTy]

def oddMulE : Expr := .wbinop .u32 .mul (.var "x") (.var "y")

theorem oddMul_typed : HasType (progSigs noFns) oddMulCtx oddMulE oddTy := by
  refine HasType.sub
    (HasType.wbinop (AtomTy.var (T := oddTy) (by simp [oddMulCtx]))
      (AtomTy.var (T := oddTy) (by simp [oddMulCtx])) (fun _ _ => trivial))
    ⟨rfl, fun ρ v hρ hv => ?_⟩
  simp only [oddMulCtx, oddTy, Ctx.holds, Entry.holds, RType.denote, Pred.denote,
    ITerm.denote] at hρ
  obtain ⟨⟨hy, hy2⟩, ⟨hx, hx2⟩, _⟩ := hρ
  obtain ⟨m, hm, hm0, _⟩ := Val.hasTy_word.1 hx
  obtain ⟨n, hn, hn0, _⟩ := Val.hasTy_word.1 hy
  simp only [IntTy.resTy, IntTy.resTerm, IntTy.signed, IntTy.modulus, mulTerm, RType.denote,
    Atom.term, Pred.denote, ITerm.denote, Bool.false_eq_true, ite_false, hm, hn,
    Val.toInt_int] at hv
  rw [hm, Val.toInt_int] at hx2
  rw [hn, Val.toInt_int] at hy2
  refine ⟨hv.1, ?_⟩
  simp only [oddTy, Pred.denote, ITerm.denote]
  rw [hv.2]
  exact oddMul_vc m n hm0 hn0 hx2 hy2

example : oddMulE.eval (progEnv noFns)
    (fun x => if x = "x" then .int 65537 else .int 65539) = .val (.int 262147) := by decide

/-! ## 3. `u32 in a` has its upper bound -/

/-- An index of type `u32 in a` is below `2^32`, whatever the length of `a`. -/
theorem idx_lt_pow32 {a : Var} {ρ : Env} {v : Val} (h : (RType.idx a).denote ρ v) :
    v.toInt < 4294967296 := by
  obtain ⟨n, hn, _, h2⟩ := Val.hasTy_word.1 h.1
  rw [hn, Val.toInt_int]
  simp only [IntTy.max] at h2
  omega

/-- The checked cast tests the bound: `2^32 as u32 in a` aborts in every
environment, even one where `a` is longer than `2^32`, in the checked and
in the erased program alike. -/
theorem cast_pow32_aborts (φ : FEnv) (ρ : Env) :
    (Expr.cast (.int 4294967296) (RType.idx "a")).eval φ ρ = .abort ∧
      (UExpr.cast (.int 4294967296) (RType.idx "a")).eval φ ρ = .abort := by
  have h : ¬ (RType.idx "a").denote ρ (.int 4294967296) := fun hd => by
    have := idx_lt_pow32 hd
    simp at this
  exact ⟨by simp [Expr.eval, castTo, Atom.eval, h], by simp [UExpr.eval, castTo, Atom.eval, h]⟩

end Goose.FixedWidth
