import Goose.Noalias.Model

/-!
# `noalias` for slices: C's `restrict` contract holds

The second half of docs/noalias.md. `Model.lean` shows that a parameter
the rule accepts views an allocation no other parameter views. Here the
specialization's body runs, and every memory access it makes is recorded
with the pointer it went through: the claim is that C11's contract for a
`restrict` parameter (6.7.3.1 ¶4) holds of that record.

**The body** is a small imperative language over the frame: integer locals,
loads and stores `b[i]` through a *base* `b`, sequencing, `if`, and
counted `for` loops. A base is how the body names memory: through its
parameter `k` (any view derived from it, `p[lo..]` included, since an
access `p[lo..][i]` is `p[lo + i]`), a global, or one of its own local
arrays. These are the only ways memory is reached by a specialization that
the compiler patch marks: its parameters' pointees and by-value parameters
are flat (no reference or slice is ever loaded out of memory), it has no
free variables and no function values (nothing captured from a caller),
and globals cannot hold references to a caller's variables (the store rule,
spec §9.2). A call is its callee's body run in place: its accesses are
recorded through the bases its arguments came from, which is what C's
"based on" means across a call.

**The evaluator** checks bounds as Goose does: an index outside its base's
view stops the run (`trap`), after which nothing is accessed.

**The contract** (`RestrictOK`): during the body, if a cell is accessed
through parameter `k` and is modified by any means, every access to it goes
through `k`. `exclusive` proves more: every access to a cell of `k`'s
allocation goes through `k`. `restrict_contract` is the corollary.

C11 6.7.3 ¶8 adds that deleting every `restrict` from a conforming program
does not change its meaning: so the program with `restrict` on the accepted
parameters means what the program without it means. The two lemmas at the
end show what the C compiler does with the license: it reorders an access
through `k` past an access through anything else (`write_comm`,
`read_write_other`), and the example file shows that for the overlapping
call `addto(a[1..], a[..7])` such a reordering computes something else.
-/

namespace Goose.Noalias

/-- How the body names memory. -/
inductive Base where
  /-- Through parameter `k`, or any view derived from it. -/
  | param (k : Nat)
  /-- A global array. -/
  | glob (g : Nat)
  /-- An array of the body's own activation. -/
  | local (v : Nat)
  deriving DecidableEq, Repr

/-- Integer expressions. Loads are expressions; stores are statements. -/
inductive Exp where
  | lit (n : Int)
  | var (x : Nat)
  | add (a b : Exp)
  | sub (a b : Exp)
  | mul (a b : Exp)
  | lt (a b : Exp)
  | load (b : Base) (i : Exp)
  deriving Repr

inductive Stmt where
  | skip
  | seq (s t : Stmt)
  | set (x : Nat) (e : Exp)
  | store (b : Base) (i e : Exp)
  | ite (c : Exp) (s t : Stmt)
  /-- `for x in 0..n { body }` -/
  | loop (x : Nat) (n : Exp) (body : Stmt)
  deriving Repr

/-- One memory access: the base it went through, the cell, and whether it
wrote. -/
structure Access where
  base : Base
  cell : Cell
  write : Bool
  deriving DecidableEq, Repr

abbrev Mem := Cell → Int

/-- What the body runs against: its frame, and the sizes of the globals and
of its own arrays. -/
structure Ctx where
  F : Frame
  gsize : Nat → Nat
  lsize : Nat → Nat

/-- The view a base stands for. A local array is a variable of the body's
own activation. -/
def Ctx.view (C : Ctx) : Base → View
  | .param k => C.F.arg k
  | .glob g => ⟨.glob g, 0, C.gsize g⟩
  | .local v => ⟨.act C.F.act v, 0, C.lsize v⟩

/-- The cell `b[i]`, if `i` is in bounds. -/
def Ctx.cell (C : Ctx) (b : Base) (i : Int) : Option Cell :=
  if 0 ≤ i ∧ i < (C.view b).len then some ((C.view b).root, (C.view b).off + i) else none

structure State where
  vars : Nat → Int
  mem : Mem
  trace : List Access
  trap : Bool

def State.setVar (st : State) (x : Nat) (n : Int) : State :=
  { st with vars := fun y => if y = x then n else st.vars y }

/-- Evaluate an expression: its value, and the state after its loads (a load
out of bounds traps). Once trapped, a load reads `0` and records nothing. -/
def Exp.eval (C : Ctx) : Exp → State → Int × State
  | .lit n, st => (n, st)
  | .var x, st => (st.vars x, st)
  | .add a b, st =>
    let r := a.eval C st; let q := b.eval C r.2; (r.1 + q.1, q.2)
  | .sub a b, st =>
    let r := a.eval C st; let q := b.eval C r.2; (r.1 - q.1, q.2)
  | .mul a b, st =>
    let r := a.eval C st; let q := b.eval C r.2; (r.1 * q.1, q.2)
  | .lt a b, st =>
    let r := a.eval C st; let q := b.eval C r.2; (if r.1 < q.1 then 1 else 0, q.2)
  | .load b i, st =>
    let r := i.eval C st
    if r.2.trap then (0, r.2) else
    match C.cell b r.1 with
    | some c => (r.2.mem c, { r.2 with trace := r.2.trace ++ [⟨b, c, false⟩] })
    | none => (0, { r.2 with trap := true })

/-- One pass of a loop: unless trapped, bind the counter and run the body. -/
def loopStep (run : State → State) (x : Nat) (st : State) (i : Nat) : State :=
  if st.trap then st else run (st.setVar x i)

/-- Run a statement. -/
def Stmt.exec (C : Ctx) : Stmt → State → State
  | .skip, st => st
  | .seq s t, st => t.exec C (s.exec C st)
  | .set x e, st =>
    let r := e.eval C st
    if r.2.trap then r.2 else r.2.setVar x r.1
  | .store b i e, st =>
    let r := i.eval C st
    let q := e.eval C r.2
    if q.2.trap then q.2 else
    match C.cell b r.1 with
    | some c => { q.2 with mem := fun d => if d = c then q.1 else q.2.mem d,
                           trace := q.2.trace ++ [⟨b, c, true⟩] }
    | none => { q.2 with trap := true }
  | .ite c s t, st =>
    let r := c.eval C st
    if r.2.trap then r.2 else if r.1 ≠ 0 then s.exec C r.2 else t.exec C r.2
  | .loop x n body, st =>
    let r := n.eval C st
    if r.2.trap then r.2 else
    (List.range r.1.toNat).foldl (loopStep (body.exec C) x) r.2

/-- A loop keeps any property of the state that the body keeps and binding
the counter keeps. -/
theorem foldl_loopStep (P : State → Prop) (run : State → State) (x : Nat)
    (hrun : ∀ st, P st → P (run st)) (hset : ∀ st (i : Nat), P st → P (st.setVar x i)) :
    ∀ (l : List Nat) (st : State), P st → P (l.foldl (loopStep run x) st) := by
  intro l
  induction l with
  | nil => intro st h; exact h
  | cons i l ih =>
    intro st h
    simp only [List.foldl]
    apply ih
    unfold loopStep
    split
    · exact h
    · exact hrun _ (hset _ _ h)

/-! ## Every access lands in its base's allocation -/

/-- Every access in a trace is in the allocation of the base it went
through. -/
def Faithful' (C : Ctx) (tr : List Access) : Prop :=
  ∀ a ∈ tr, a.cell.1 = (C.view a.base).root

theorem cell_root {C : Ctx} {b : Base} {i : Int} {c : Cell} (h : C.cell b i = some c) :
    c.1 = (C.view b).root := by
  unfold Ctx.cell at h
  split at h
  · cases h; rfl
  · cases h

theorem faithful_append {C : Ctx} {tr : List Access} {a : Access} (h : Faithful' C tr)
    (ha : a.cell.1 = (C.view a.base).root) : Faithful' C (tr ++ [a]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · simp at hx; subst hx; exact ha

theorem Exp.eval_faithful (C : Ctx) (e : Exp) (st : State) (h : Faithful' C st.trace) :
    Faithful' C (e.eval C st).2.trace := by
  induction e generalizing st with
  | lit => exact h
  | var => exact h
  | add a b iha ihb => exact ihb _ (iha _ h)
  | sub a b iha ihb => exact ihb _ (iha _ h)
  | mul a b iha ihb => exact ihb _ (iha _ h)
  | lt a b iha ihb => exact ihb _ (iha _ h)
  | load b i ih =>
    have hi := ih st h
    simp only [Exp.eval]
    split
    · exact hi
    · split
      · next c hc => exact faithful_append hi (cell_root hc)
      · exact hi

theorem Stmt.exec_faithful (C : Ctx) (s : Stmt) (st : State) (h : Faithful' C st.trace) :
    Faithful' C (s.exec C st).trace := by
  induction s generalizing st with
  | skip => exact h
  | seq s t ihs iht => exact iht _ (ihs _ h)
  | set x e =>
    have he := Exp.eval_faithful C e st h
    simp only [Stmt.exec]
    split
    · exact he
    · exact he
  | store b i e =>
    have hi := Exp.eval_faithful C i st h
    have he := Exp.eval_faithful C e _ hi
    simp only [Stmt.exec]
    split
    · exact he
    · split
      · next c hc => exact faithful_append he (cell_root hc)
      · exact he
  | ite c s t ihs iht =>
    have hc := Exp.eval_faithful C c st h
    simp only [Stmt.exec]
    split
    · exact hc
    · split
      · exact ihs _ hc
      · exact iht _ hc
  | loop x n body ih =>
    have hn := Exp.eval_faithful C n st h
    simp only [Stmt.exec]
    split
    · exact hn
    · exact foldl_loopStep (fun st => Faithful' C st.trace) _ x (fun _ hs => ih _ hs)
        (fun _ _ hs => hs) _ _ hn

/-! ## The contract -/

/-- C11 6.7.3.1 ¶4 for the `restrict` parameter `k`, over the accesses of
one execution of the body: if a cell is accessed through `k` and modified
by any means, every access to it is through `k`. -/
def RestrictOK (k : Nat) (tr : List Access) : Prop :=
  ∀ a ∈ tr, a.base = .param k → (∃ w ∈ tr, w.cell = a.cell ∧ w.write = true) →
    ∀ b ∈ tr, b.cell = a.cell → b.base = .param k

instance (k : Nat) (tr : List Access) : Decidable (RestrictOK k tr) := by
  unfold RestrictOK; infer_instance

/-- **Exclusive access.** In a frame satisfying the invariant, every access
the body makes to a cell of an accepted parameter's allocation goes through
that parameter. -/
theorem exclusive {C : Ctx} (hF : Inv C.F) {k : Nat} (hk : C.F.ok k = true)
    {tr : List Access} (htr : Faithful' C tr) :
    ∀ b ∈ tr, b.cell.1 = (C.F.arg k).root → b.base = .param k := by
  intro b hb hroot
  rw [htr b hb] at hroot
  obtain ⟨a', v', hk'⟩ := hF.isVar k hk
  cases hbase : b.base with
  | param j =>
    by_cases hj : j = k
    · rw [hj]
    · rw [hbase] at hroot
      exact absurd hroot (hF.apart k j hk hj)
  | glob g => rw [hbase] at hroot; rw [hk'] at hroot; simp [Ctx.view] at hroot
  | «local» v =>
    rw [hbase] at hroot
    simp only [Ctx.view] at hroot
    have := hF.older k (by
      rcases Nat.lt_or_ge k C.F.args.length with hlt | hge
      · exact hlt
      · have : C.F.arg k = ⟨.stat 0, 0, 0⟩ := getD_of_ge hge
        rw [this] at hk'; simp at hk')
    rw [← hroot] at this
    simp [Loc.before] at this

/-- **The `restrict` contract.** Run from an empty trace in a frame
satisfying the invariant, the body meets C11 6.7.3.1 ¶4 for every
parameter the rule accepted. -/
theorem restrict_contract {C : Ctx} (hF : Inv C.F) {k : Nat} (hk : C.F.ok k = true)
    (s : Stmt) (st : State) (h0 : st.trace = []) :
    RestrictOK k (s.exec C st).trace := by
  have htr := Stmt.exec_faithful C s st (by rw [h0]; intro a ha; simp at ha)
  have hex := exclusive hF hk htr
  intro a ha hak _ b hb' hab
  apply hex b hb'
  rw [hab, htr a ha, hak]
  rfl

/-- The same, for every frame a run reaches. -/
theorem restrict_contract_reach {C : Ctx} (hR : Reach C.F) {k : Nat} (hk : C.F.ok k = true)
    (s : Stmt) (st : State) (h0 : st.trace = []) :
    RestrictOK k (s.exec C st).trace :=
  restrict_contract hR.inv hk s st h0

/-! ## What the license buys

The C compiler, given `restrict`, moves an access through `k` past an access
through another pointer, which `exclusive` shows are to different cells.
On different cells, two writes commute and a read does not see a write. -/

def Mem.write (m : Mem) (c : Cell) (v : Int) : Mem := fun d => if d = c then v else m d

theorem write_comm (m : Mem) {c d : Cell} (h : c ≠ d) (v w : Int) :
    (m.write c v).write d w = (m.write d w).write c v := by
  funext x
  simp only [Mem.write]
  by_cases hx : x = d
  · subst hx; simp [Ne.symm h]
  · simp [hx]

theorem read_write_other (m : Mem) {c d : Cell} (h : c ≠ d) (v : Int) :
    (m.write c v) d = m d := by
  simp [Mem.write, Ne.symm h]

end Goose.Noalias
