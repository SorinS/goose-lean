import Goose.Ref.Syntax

/-!
# λG with a store: small-step semantics

`step` takes a configuration one step: it runs the head statement of the
innermost activation, or returns from it when its code is done. It is a
function, so the semantics is deterministic, and its outcome is the next
configuration, the program's result (`done`), an abort (a failed checked
cast, as in λG), or going wrong.

It goes wrong where Goose has a run-time trap that the typing rules out
(an index out of bounds, `pop` on an empty array: Goose aborts there,
spec §9.3, and the bounds-check pass removes the check where it is
proved, §10.5), where a value or a reference is of the wrong kind (a type
error), and, in the checked semantics, where an annotation fails: a loop
invariant at the loop's head, a callee's parameter refinements at entry,
its result refinement at return.

`chk` selects the semantics. `true` is the checked one: λG's checked
evaluator for expressions (`Expr.eval`, the debug build, in which signed
overflow goes wrong) and every annotation tested. `false` is the erased
program: the erased expressions (`UExpr.eval`, the release build, in which
signed arithmetic wraps) and no annotation tested. Both keep the casts and
the traps.

Writes are strong updates of the store (`Store.set`): every reference to
the location sees them, as Goose has it (no aliasing restrictions, spec
§9.1).
-/

namespace Goose.Ref

open Goose.Core

/-- The callee's environment: each parameter bound to its argument, every
other variable to `0`, as λG's `bindArgs` does. -/
def bindR (names : List Var) (pvals : List RVal) : REnv :=
  lookupD (.val (.int 0)) (names.zip pvals)

/-- What evaluates λG's expressions: the pure functions of a λG program,
checked (`φc`) and erased (`φe`). -/
structure PureEnv where
  φc : FEnv
  φe : FEnv

/-- A pure expression, checked or erased. -/
def evalPure (pe : PureEnv) (chk : Bool) (e : Expr) (ρ : Env) : Res :=
  if chk then e.eval pe.φc ρ else e.erase.eval pe.φe ρ

/-- An argument's value: an atom is read in the view (a copy); a reference
argument passes the variable's reference itself. -/
def argVal (σ : Store) (ρ : REnv) : Arg → RVal
  | .val a => .val (a.eval (viewEnv σ ρ))
  | .ref y => ρ y

/-- Whether a parameter of kind `k` may receive `r`: a value for a value,
a reference to a cell of type `B` for `cell B`, to an array for `arr`. -/
def kindOK (σ : Store) : Kind → RVal → Bool
  | .val, .val _ => true
  | .cell B, .ref ℓ => match σ ℓ with
    | some (.cell B' _) => decide (B' = B)
    | _ => false
  | .arr, .ref ℓ => match σ ℓ with
    | some (.arr _) => true
    | _ => false
  | _, _ => false

/-- The environment a function's signature is read in. -/
def paramEnv (σ : Store) (d : FnDef) (pvals : List RVal) : Env :=
  viewEnv σ (bindR d.pnames pvals)

/-- `T` returns: its result atom, read in its view, checked against its
result refinement, is bound in the caller (or is the program's result). -/
def stepRet (chk : Bool) (σ : Store) (next : Nat) (T : Frame) (rest : List Frame) : Outcome :=
  let v := T.fn.res.eval (viewEnv σ T.ρ)
  if chk && !decide (T.fn.ret.denote (paramEnv σ T.fn T.pvals) v) then .wrong else
  match rest with
  | [] => .done v
  | F :: rest' => .next ⟨σ, next, { F with ρ := F.ρ.set T.dest (.val v) } :: rest'⟩

/-- `T` runs its head statement `s`, with `k` after it. -/
def stepStmt (P : Prog) (pe : PureEnv) (chk : Bool) (σ : Store) (next : Nat) (T : Frame)
    (s : Stmt) (k : List Stmt) (rest : List Frame) : Outcome :=
  let E := viewEnv σ T.ρ
  let cont (σ' : Store) (ρ' : REnv) (code : List Stmt) : Outcome :=
    .next ⟨σ', next, { T with ρ := ρ', code := code } :: rest⟩
  match s with
  | .skip => cont σ T.ρ k
  | .seq s t => cont σ T.ρ (s :: t :: k)
  | .let_ x e =>
    match evalPure pe chk e E with
    | .val v => cont σ (T.ρ.set x (.val v)) k
    | .abort => .abort
    | .wrong => .wrong
  | .varCell x sl B a =>
    if (a.eval E).hasTy B then
      cont (σ.set (.act T.act sl) (.cell B (a.eval E))) (T.ρ.set x (.ref (.act T.act sl))) k
    else .wrong
  | .varArr x sl => cont (σ.set (.act T.act sl) (.arr [])) (T.ρ.set x (.ref (.act T.act sl))) k
  | .glob x g =>
    match σ (.glob g) with
    | some (.arr _) => cont σ (T.ρ.set x (.ref (.glob g))) k
    | _ => .wrong
  | .bindRef x y _ =>
    match T.ρ y with
    | .ref ℓ => cont σ (T.ρ.set x (.ref ℓ)) k
    | .val _ => .wrong
  | .rebind x y =>
    match T.ρ x, T.ρ y with
    | .ref _, .ref ℓ => cont σ (T.ρ.set x (.ref ℓ)) k
    | _, _ => .wrong
  | .assign x a =>
    match T.ρ x with
    | .ref ℓ =>
      match σ ℓ with
      | some (.cell B _) =>
        if (a.eval E).hasTy B then cont (σ.set ℓ (.cell B (a.eval E))) T.ρ k else .wrong
      | _ => .wrong
    | .val _ => .wrong
  | .store x i a =>
    match T.ρ x with
    | .ref ℓ =>
      match σ ℓ, i.eval E, a.eval E with
      | some (.arr xs), .int n, .int m =>
        if 0 ≤ n ∧ n < xs.length then cont (σ.set ℓ (.arr (xs.set n.toNat m))) T.ρ k
        else .wrong
      | _, _, _ => .wrong
    | .val _ => .wrong
  | .push x a =>
    match T.ρ x with
    | .ref ℓ =>
      match σ ℓ, a.eval E with
      | some (.arr xs), .int m => cont (σ.set ℓ (.arr (xs ++ [m]))) T.ρ k
      | _, _ => .wrong
    | .val _ => .wrong
  | .pop y x =>
    match T.ρ x with
    | .ref ℓ =>
      match σ ℓ with
      | some (.arr xs) =>
        match xs.getLast? with
        | some m => cont (σ.set ℓ (.arr xs.dropLast)) (T.ρ.set y (.val (.int m))) k
        | none => .wrong
      | _ => .wrong
    | .val _ => .wrong
  | .ite c s t =>
    match c.eval E with
    | .bool true => cont σ T.ρ (s :: k)
    | .bool false => cont σ T.ρ (t :: k)
    | _ => .wrong
  | .loop t e I body =>
    if chk && !decide (Ctx.holds E I) then .wrong else
    match evalPure pe chk e E with
    | .val (.bool true) => cont σ (T.ρ.set t (.val (.bool true))) (body :: .loop t e I body :: k)
    | .val (.bool false) => cont σ (T.ρ.set t (.val (.bool false))) k
    | .val _ => .wrong
    | .abort => .abort
    | .wrong => .wrong
  | .call x f args site =>
    match P f with
    | none => .wrong
    | some d =>
      let pv := args.map (argVal σ T.ρ)
      if pv.length = d.params.length ∧ (d.params.zip pv).all (fun q => kindOK σ q.1.kind q.2) then
        if chk && !decide (Ctx.holds (paramEnv σ d pv) d.sigCtx) then .wrong else
        .next ⟨σ, next + 1,
          ⟨next, d, pv, bindR d.pnames pv, [d.body], x, σ, Goose.Noalias.argOK T.ok site⟩ ::
            { T with code := k } :: rest⟩
      else .wrong

/-- One step of the innermost activation `T`, below which `rest` waits. -/
def stepTop (P : Prog) (pe : PureEnv) (chk : Bool) (σ : Store) (next : Nat) (T : Frame)
    (rest : List Frame) : Outcome :=
  match T.code with
  | [] => stepRet chk σ next T rest
  | s :: k => stepStmt P pe chk σ next T s k rest

/-- One step of a configuration. -/
def step (P : Prog) (pe : PureEnv) (chk : Bool) (c : Config) : Outcome :=
  match c.stack with
  | [] => .wrong
  | T :: rest => stepTop P pe chk c.σ c.next T rest

/-- `n` steps, or the outcome that ended the run earlier. -/
def run (P : Prog) (pe : PureEnv) (chk : Bool) : Nat → Config → Outcome
  | 0, c => .next c
  | n + 1, c =>
    match step P pe chk c with
    | .next c' => run P pe chk n c'
    | o => o

/-- The store a program starts with: its global arrays. -/
def initStore (G : Nat → List Int) : Store
  | .glob g => some (.arr (G g))
  | _ => none

/-- The configuration a program starts in: `main`'s activation, number 0,
with no parameters. -/
def Config.init (main : FnDef) (G : Nat → List Int) : Config :=
  ⟨initStore G, 1, [⟨0, main, [], fun _ => .val (.int 0), [main.body], "", initStore G,
    fun _ => false⟩]⟩

end Goose.Ref
