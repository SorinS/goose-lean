import Goose.Noalias.Restrict

/-!
# `noalias` for slices: worked examples

The kernel of docs/noalias.md:

```goose
fn addto(dst: i64[:], src: const i64[:]) {
    for i in 0..dst.len { dst[i] += src[i]; }
}
```

1. **The rule on call sites.** `addto(a, b)` from `main`, with `a` and `b`
   two of `main`'s arrays, passes both parameters (`addto_ab`).
   `addto(a[1..], a[..7])`, which Goose accepts, passes neither
   (`addto_overlap`). A global beside a local passes the local only
   (`addto_global`). A class of the caller's parameter beside a global
   passes nothing when the caller was itself handed that global
   (`via_param_global`), and two of the caller's parameters pass on only
   what the caller's own call site established (`via_params`).
2. **Why the overlapping call is refused.** With two distinct arrays the
   loop computes the same whether it runs element by element or as a
   vectorizer would, every load of `src` before any store to `dst`
   (`addto_seq_eq_vec`). On `a[1..]` and `a[..7]` the two orders differ:
   element by element they compute prefix sums, the vector order adds
   each element to its old neighbour (`addto_seq_ne_vec`), and the
   execution breaks `restrict`'s contract (`overlap_breaks_contract`).
3. **The theorems, applied.** For `addto(a, b)` the frame is reached from
   `main` (`ab_reach`), so the body meets the contract for both parameters
   (`ab_contract`).
-/

namespace Goose.Noalias.Examples

open Goose.Noalias

/-! ## 1. The rule -/

def noCaller : Nat → Bool := fun _ => false

/-- `addto(a, b)`: two of the caller's own arrays. -/
def siteAB : List SRoot := [.local 0, .local 1]

theorem addto_ab : argOK noCaller siteAB 0 = true ∧ argOK noCaller siteAB 1 = true := by
  decide

/-- `addto(a[1..], a[..7])`: one array, twice. -/
def siteOverlap : List SRoot := [.local 0, .local 0]

theorem addto_overlap :
    argOK noCaller siteOverlap 0 = false ∧ argOK noCaller siteOverlap 1 = false := by
  decide

/-- `addg(gbuf[1..], b[..7])`, whose body may also name `gbuf`: the global
is refused, the local passes. -/
def siteGlobal : List SRoot := [.glob 0, .local 1]

theorem addto_global :
    argOK noCaller siteGlobal 0 = false ∧ argOK noCaller siteGlobal 1 = true := by
  decide

/-- `fn c(x: i64[:]) { addto(x[1..], gbuf[..7]); }`, called as `c(gbuf)`:
`c`'s parameter was refused at its own call site (a global), so the class
standing for it is refused too, and the global is never a candidate. -/
def cOK : Nat → Bool := argOK noCaller [.glob 0]

theorem via_param_global :
    cOK 0 = false ∧ argOK cOK [.param 0, .glob 0] 0 = false ∧
      argOK cOK [.param 0, .glob 0] 1 = false := by
  decide

/-- `fn f(p: i64[:], q: i64[:]) { addto(p[1..], q); addto(p[1..], p); }`,
called as `f(a, b)`: the first inner call passes both, the second neither. -/
def fOK : Nat → Bool := argOK noCaller siteAB

theorem via_params :
    argOK fOK [.param 0, .param 1] 0 = true ∧ argOK fOK [.param 0, .param 1] 1 = true ∧
      argOK fOK [.param 0, .param 0] 0 = false ∧ argOK fOK [.param 0, .param 0] 1 = false := by
  decide

/-! ## 2. Element by element, and in the vectorizer's order -/

/-- `for i in 0..n { dst[i] = dst[i] + src[i] }`, with `dst` parameter 0 and
`src` parameter 1, and `n` in variable 1. -/
def addto (n : Exp) : Stmt :=
  .loop 0 n (.store (.param 0) (.var 0) (.add (.load (.param 0) (.var 0)) (.load (.param 1) (.var 0))))

/-- The order a vectorizer uses when it may assume `restrict`: every load of
`src` (here into the body's own array 0), then every store to `dst`. -/
def addtoVec (n : Exp) : Stmt :=
  .seq (.loop 0 n (.store (.local 0) (.var 0) (.load (.param 1) (.var 0))))
       (.loop 0 n (.store (.param 0) (.var 0) (.add (.load (.param 0) (.var 0))
                                                     (.load (.local 0) (.var 0)))))

/-- `main`'s arrays: `a = [1 … 8]` is variable 0 of activation 0, and
`b = [10, 20, … 80]` variable 1. -/
def mem0 : Mem := fun c =>
  match c.1 with
  | .act 0 0 => if 0 ≤ c.2 ∧ c.2 < 8 then c.2 + 1 else 0
  | .act 0 1 => if 0 ≤ c.2 ∧ c.2 < 8 then 10 * (c.2 + 1) else 0
  | _ => 0

def st0 : State := ⟨fun _ => 0, mem0, [], false⟩

def ctxOf (args : List View) (ok : Nat → Bool) : Ctx :=
  ⟨⟨1, args, ok⟩, fun _ => 0, fun _ => 8⟩

def aView : View := ⟨.act 0 0, 0, 8⟩
def bView : View := ⟨.act 0 1, 0, 8⟩

/-- `addto(a, b)`, parameters as the rule accepted them. -/
def ctxAB : Ctx := ctxOf [aView, bView] (argOK noCaller siteAB)

/-- `addto(a[1..], a[..7])`. -/
def ctxOverlap : Ctx := ctxOf [⟨.act 0 0, 1, 7⟩, ⟨.act 0 0, 0, 7⟩] (argOK noCaller siteOverlap)

def cellsA : List Cell := (List.range 8).map fun i => (.act 0 0, Int.ofNat i)

def readA (st : State) : List Int := cellsA.map st.mem

/-- Two distinct arrays: the vectorizer's order computes what the loop does. -/
theorem addto_seq_eq_vec :
    readA ((addto (.lit 8)).exec ctxAB st0) = [11, 22, 33, 44, 55, 66, 77, 88] ∧
    readA ((addtoVec (.lit 8)).exec ctxAB st0) = [11, 22, 33, 44, 55, 66, 77, 88] := by
  decide

/-- One array, shifted: element by element the loop computes prefix sums;
in the vectorizer's order it does not. -/
theorem addto_seq_ne_vec :
    readA ((addto (.lit 7)).exec ctxOverlap st0) = [1, 3, 6, 10, 15, 21, 28, 36] ∧
    readA ((addtoVec (.lit 7)).exec ctxOverlap st0) = [1, 3, 5, 7, 9, 11, 13, 15] := by
  decide

/-- And that execution breaks the contract `restrict` on `dst` would
impose: cell 1 is written through `dst` and read through `src`. -/
theorem overlap_breaks_contract :
    ¬ RestrictOK 0 ((addto (.lit 7)).exec ctxOverlap st0).trace := by
  decide

/-! ## 3. The theorems, applied to `addto(a, b)` -/

theorem ab_faithful : Faithful ⟨0, [], noCaller⟩ siteAB [aView, bView] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ => simp [aView, Loc.live]
    | 1, _ => simp [bView, Loc.live]
  · intro i v h
    match i, h with
    | 0, h => simp [siteAB] at h; subst h; rfl
    | 1, h => simp [siteAB] at h; subst h; rfl
    | n + 2, h => simp [siteAB, List.getD] at h
  · intro i k h
    match i, h with
    | 0, h => simp [siteAB] at h
    | 1, h => simp [siteAB] at h
    | n + 2, h => simp [siteAB, List.getD] at h
  · intro i g h
    match i, h with
    | 0, h => simp [siteAB] at h
    | 1, h => simp [siteAB] at h
    | n + 2, h => simp [siteAB, List.getD] at h
  · intro i h
    match i, h with
    | 0, h => simp [siteAB] at h
    | 1, h => simp [siteAB] at h
    | n + 2, h => simp [siteAB, List.getD] at h

/-- The callee's frame of `addto(a, b)` is reached from `main`. -/
theorem ab_reach : Reach ctxAB.F :=
  Reach.call (Reach.main 0) ab_faithful (by decide) (fun _ h => h)

/-- So `addto`'s body meets `restrict`'s contract on both parameters. -/
theorem ab_contract (k : Nat) (hk : k < 2) :
    RestrictOK k ((addto (.lit 8)).exec ctxAB st0).trace := by
  have hok : ctxAB.F.ok k = true := by
    match k, hk with
    | 0, _ => decide
    | 1, _ => decide
  exact restrict_contract_reach ab_reach hok _ st0 rfl

end Goose.Noalias.Examples
