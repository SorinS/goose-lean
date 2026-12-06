/-!
# `noalias` for slices: the memory model and the root-class rule

Phase 2, item 4. docs/noalias.md has the whole argument; this file is its
first half.

**What Goose gives.** Goose has no aliasing or exclusivity rules (spec §9.1,
reference §12): a function `addto(dst: i64[:], src: const i64[:])` may be
called as `addto(a[1..], a[..7])`, a writable and a read-only view of one
array that overlap. So a slice parameter's *type* never makes it `restrict`.
What does is the compiler's specialization: every specialization is keyed on
the **root classes** of its reference and slice arguments (spec §9.2, §10.2;
`GetOrCreateSpec` in `src/typecheck_calls.h`). An argument is *exactly*
rooted at a variable when that variable's own storage holds what it views;
exact arguments with the same root share a class, and every other argument
gets a class of its own. Two distinct classes are therefore two different
variables when both are exact and both are *variables*: but a class can also
stand for one of the caller's own parameters, which may be anything its own
caller passed, a global included. That is the gap this rule closes.

**The rule** (`argOK`). At a call site, each pointer argument is described
statically (`SRoot`): exactly rooted at a variable of the caller's own
activation (`local`), at the class of one of the caller's parameters
(`param`), at a global (`glob`), static data such as a string literal
(`static`), or anything the compiler cannot place (`other`: an inexact root,
a variable of an enclosing function, a slice loaded out of memory). An
argument is accepted when it is `local`, or `param k` for a parameter `k`
the rule accepted in the caller, and it is `apart` from every other
argument of the call. A specialization keeps, for each parameter, the
conjunction of what all its call sites gave (`ok ≤ argOK …` below).

**The memory model.** Storage is a set of allocations (`Loc`): globals,
static data, and the variables of activations, numbered in the order the
activations began. A slice is a view `(root, off, len)` of one allocation;
the cells it covers are `(root, off) … (root, off + len - 1)`. Distinct
allocations share no cell. That is C's object model (each variable is its
own object, C11 6.2.4, 6.5.6 ¶8), and Goose's bounds checks keep every
access inside the view it goes through.

**What is proved.**
* `disjoint_of_root_ne`: views of distinct allocations are disjoint.
* `call_inv`: if the caller's frame satisfies the invariant `Inv` and the
  static description of a call site is faithful to the run (`Faithful`),
  the callee's frame satisfies `Inv` for the parameters the rule accepted.
  `Reach.inv` iterates it down any chain of calls from `main`.
* `disjoint_of_inv`: in a frame satisfying `Inv`, an accepted parameter's
  view is disjoint from every other parameter's view.

`Faithful` is what is trusted of the compiler: that its root tracking
places each argument where it says (spec §9.2's exactness). The model does
not derive it from Goose's typing; relating the two needs references and
mutation in λG, which is item 7.
-/

namespace Goose.Noalias

/-! ## Storage, views and cells -/

/-- An allocation: a global, static data (a literal), or variable `v` of
activation `a`. Activations are numbered in the order they begin, so a
caller's number is below its callee's. -/
inductive Loc where
  | glob (g : Nat)
  | stat (s : Nat)
  | act (a v : Nat)
  deriving DecidableEq, Repr

/-- A cell: element `i` of an allocation. -/
abbrev Cell := Loc × Int

/-- A slice value: `len` elements of allocation `root` from `off`. In C it
is a data pointer `&root[off]` and a length. -/
structure View where
  root : Loc
  off : Int
  len : Nat
  deriving DecidableEq, Repr

/-- The cells a view covers. -/
def View.covers (s : View) (c : Cell) : Prop :=
  c.1 = s.root ∧ s.off ≤ c.2 ∧ c.2 < s.off + s.len

instance (s : View) (c : Cell) : Decidable (s.covers c) := by
  unfold View.covers; infer_instance

/-- Two views are disjoint when no cell is covered by both. -/
def Disjoint (s t : View) : Prop := ∀ c, s.covers c → t.covers c → False

/-- Views of distinct allocations never overlap, whatever their offsets and
lengths. -/
theorem disjoint_of_root_ne {s t : View} (h : s.root ≠ t.root) : Disjoint s t :=
  fun _ hs ht => h (hs.1.symm.trans ht.1)

/-- `a[1..]` and `a[..7]` of an 8-element array overlap: cell 1 is in both. -/
theorem shifted_views_overlap : ¬ Disjoint ⟨.act 0 0, 1, 7⟩ ⟨.act 0 0, 0, 7⟩ :=
  fun h => h (.act 0 0, 1) (by decide) (by decide)

/-! ## Call sites, as the compiler classifies them -/

/-- How the compiler places one pointer argument of a call site (a slice or
a reference, or a value holding one). -/
inductive SRoot where
  /-- Exactly rooted at variable `v` of the caller's own activation (the
  owner of `v`'s storage, for a component of a root struct). -/
  | local (v : Nat)
  /-- Exactly rooted at the class of the caller's parameter `k`. -/
  | param (k : Nat)
  /-- Exactly rooted at global `g`. -/
  | glob (g : Nat)
  /-- Static data: a literal, which is no variable's storage. -/
  | static
  /-- Anything else: an inexact root (it only bounds a lifetime), a variable
  of an enclosing function, a pool, an argument that points nowhere yet. -/
  | other
  deriving DecidableEq, Repr

/-- Whether two arguments, the first a candidate for `restrict`, are known
to view different allocations. A local of the caller's activation is apart
from everything that existed before it began (the caller's parameters,
globals, literals) and from its other locals. A caller's parameter is apart
from the caller's locals, from its other parameters (given that the rule
accepted it in the caller), and from globals and literals (likewise). -/
def apart : SRoot → SRoot → Bool
  | .local v, .local w => v != w
  | .local _, .param _ => true
  | .local _, .glob _ => true
  | .local _, .static => true
  | .param _, .local _ => true
  | .param k, .param j => k != j
  | .param _, .glob _ => true
  | .param _, .static => true
  | _, _ => false

/-- The rule: argument `i` of `site` may be passed to a `restrict`
parameter, given the caller's accepted parameters `callerOK`. -/
def argOK (callerOK : Nat → Bool) (site : List SRoot) (i : Nat) : Bool :=
  let r := site.getD i .other
  let own : Bool := match r with
    | .local _ => true
    | .param k => callerOK k
    | _ => false
  own && (List.range site.length).all fun j => j == i || apart r (site.getD j .other)

/-! ## Frames and the invariant -/

/-- One activation of a specialization: its number, its pointer arguments
by parameter index, and the parameters the rule accepted at its call site
(for a specialization, what every call site agreed on). -/
structure Frame where
  act : Nat
  args : List View
  ok : Nat → Bool

/-- A parameter past the end has a placeholder view in static data. -/
def Frame.arg (F : Frame) (k : Nat) : View := F.args.getD k ⟨.stat 0, 0, 0⟩

/-- The allocation existed before activation `a` began. -/
def Loc.before (l : Loc) (a : Nat) : Prop :=
  match l with
  | .act b _ => b < a
  | _ => True

/-- The allocation exists while activation `a` runs: it belongs to `a` or
to an activation older than `a`. -/
def Loc.live (l : Loc) (a : Nat) : Prop :=
  match l with
  | .act b _ => b ≤ a
  | _ => True

/-- The invariant of a frame: every argument views storage older than the
activation, and an accepted parameter views a variable (not a global, not a
literal) that no other parameter of the frame views. -/
structure Inv (F : Frame) : Prop where
  older : ∀ j, j < F.args.length → (F.arg j).root.before F.act
  isVar : ∀ k, F.ok k → ∃ a v, (F.arg k).root = .act a v
  apart : ∀ k j, F.ok k → j ≠ k → (F.arg j).root ≠ (F.arg k).root

/-- The static description of a call site in frame `F` is faithful to the
arguments the call passes: this is what is trusted of the compiler's root
tracking. A `local v` argument views `F`'s own variable `v`; a `param k`
argument views the allocation `F`'s parameter `k` views; a `glob g`
argument views global `g`; a `static` argument views a literal; any
argument views storage that exists while `F` runs. -/
structure Faithful (F : Frame) (site : List SRoot) (args : List View) : Prop where
  length : args.length = site.length
  live : ∀ i, i < args.length → (args.getD i ⟨.stat 0, 0, 0⟩).root.live F.act
  local_ : ∀ i v, site.getD i .other = .local v → (args.getD i ⟨.stat 0, 0, 0⟩).root = .act F.act v
  param : ∀ i k, site.getD i .other = .param k →
    k < F.args.length ∧ (args.getD i ⟨.stat 0, 0, 0⟩).root = (F.arg k).root
  glob : ∀ i g, site.getD i .other = .glob g → (args.getD i ⟨.stat 0, 0, 0⟩).root = .glob g
  static : ∀ i, site.getD i .other = .static → ∃ s, (args.getD i ⟨.stat 0, 0, 0⟩).root = .stat s

theorem getD_of_ge {α} {l : List α} {i : Nat} {d : α} (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

/-- `!=` on `Nat`, without `LawfulBEq` (whose instance is classical). -/
theorem ne_of_bne {a b : Nat} (h : (a != b) = true) : a ≠ b := by
  intro e; subst e
  have : (a == a) = true := Nat.beq_refl a
  rw [bne, this] at h; cases h

/-- What `argOK` says, unfolded. -/
theorem argOK_spec {callerOK : Nat → Bool} {site : List SRoot} {i : Nat}
    (h : argOK callerOK site i = true) :
    i < site.length ∧
    ((∃ v, site.getD i .other = .local v) ∨
      ∃ k, site.getD i .other = .param k ∧ callerOK k = true) ∧
    ∀ j, j < site.length → j ≠ i → apart (site.getD i .other) (site.getD j .other) = true := by
  unfold argOK at h
  obtain ⟨hown, hall⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨?_, ?_, fun j hj hji => ?_⟩
  rotate_left 2
  · rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hall j (List.mem_range.mpr hj)) with h3 | h3
    · exact absurd (Nat.eq_of_beq_eq_true h3) hji
    · exact h3
  · rcases Nat.lt_or_ge i site.length with hlt | hge
    · exact hlt
    · rw [getD_of_ge hge] at hown
      simp at hown
  · revert hown
    cases site.getD i .other with
    | «local» v => intro _; exact Or.inl ⟨v, rfl⟩
    | param k => intro h; exact Or.inr ⟨k, rfl, h⟩
    | glob _ => intro h; cases h
    | static => intro h; cases h
    | other => intro h; cases h

/-- The rule is monotone in what the caller accepted: a caller that
accepts fewer parameters lets fewer arguments through. -/
theorem argOK_mono {c c' : Nat → Bool} (hc : ∀ k, c' k = true → c k = true)
    {site : List SRoot} {i : Nat} (h : argOK c' site i = true) : argOK c site i = true := by
  unfold argOK at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨?_, h.2⟩
  have := h.1
  revert this
  cases site.getD i .other <;> simp_all

/-! ## The call step -/

/-- The callee's frame satisfies the invariant, for any choice of accepted
parameters that the rule allows at this call site. The callee's activation
is newer than the caller's. -/
theorem call_inv {F : Frame} {site : List SRoot} {args : List View} {act' : Nat}
    {ok' : Nat → Bool} (hF : Inv F) (hf : Faithful F site args) (hact : F.act < act')
    (hok : ∀ i, ok' i = true → argOK F.ok site i = true) :
    Inv ⟨act', args, ok'⟩ := by
  have argD : ∀ i, Frame.arg ⟨act', args, ok'⟩ i = args.getD i ⟨.stat 0, 0, 0⟩ := fun _ => rfl
  -- What an accepted argument views: a variable of `F` or of an older activation,
  -- and never the root of an argument the rule keeps apart from it.
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [argD]
    have := hf.live j hj
    revert this
    cases (args.getD j ⟨.stat 0, 0, 0⟩).root <;> simp [Loc.live, Loc.before] <;> omega
  · intro k hk
    rw [argD]
    obtain ⟨_, hown, _⟩ := argOK_spec (hok k hk)
    rcases hown with ⟨v, hv⟩ | ⟨p, hp, hcp⟩
    · exact ⟨F.act, v, hf.local_ k v hv⟩
    · rw [(hf.param k p hp).2]; exact hF.isVar p hcp
  · intro k j hk hjk
    rw [argD, argD]
    obtain ⟨hklt, hown, hall⟩ := argOK_spec (hok k hk)
    by_cases hj : j < site.length
    · have hap := hall j hj hjk
      have hlen := hf.length
      rcases hown with ⟨v, hv⟩ | ⟨p, hp, hcp⟩
      · rw [hv] at hap
        rw [hf.local_ k v hv]
        revert hap
        cases hsj : site.getD j .other with
        | «local» w =>
          intro hap; rw [hf.local_ j w hsj]
          intro he; cases he; exact ne_of_bne hap rfl
        | param q =>
          intro _
          rw [(hf.param j q hsj).2]
          have := hF.older q (hf.param j q hsj).1
          intro he; rw [he] at this; simp [Loc.before] at this
        | glob g => intro _; rw [hf.glob j g hsj]; simp
        | static => intro _; obtain ⟨s, hs⟩ := hf.static j hsj; rw [hs]; simp
        | other => simp [apart]
      · rw [hp] at hap
        rw [(hf.param k p hp).2]
        obtain ⟨a, v, hav⟩ := hF.isVar p hcp
        revert hap
        cases hsj : site.getD j .other with
        | «local» w =>
          intro _
          rw [hf.local_ j w hsj]
          have := hF.older p (hf.param k p hp).1
          rw [hav] at this ⊢; simp [Loc.before] at this; simp; omega
        | param q =>
          intro hap
          rw [(hf.param j q hsj).2]
          exact hF.apart p q hcp (Ne.symm (ne_of_bne hap))
        | glob g => intro _; rw [hf.glob j g hsj, hav]; simp
        | static => intro _; obtain ⟨s, hs⟩ := hf.static j hsj; rw [hs, hav]; simp
        | other => simp [apart]
    · -- No argument there: the placeholder is static data, the accepted one a variable.
      rw [getD_of_ge (by rw [hf.length]; omega)]
      rcases hown with ⟨v, hv⟩ | ⟨p, hp, hcp⟩
      · rw [hf.local_ k v hv]; simp
      · rw [(hf.param k p hp).2]
        obtain ⟨a, v, hav⟩ := hF.isVar p hcp
        rw [hav]; simp

/-- `main`'s frame, with no parameters, satisfies the invariant. -/
theorem inv_main (a : Nat) (ok : Nat → Bool) (hok : ∀ k, ok k = false) : Inv ⟨a, [], ok⟩ :=
  ⟨fun _ h => absurd h (by simp), fun k h => by simp [hok k] at h,
   fun k _ h _ => by simp [hok k] at h⟩

/-- The frames a run reaches: `main`'s, then each call's, made at a site
whose description is faithful, in a newer activation, accepting no more than
the rule allows. -/
inductive Reach : Frame → Prop where
  | main (a : Nat) : Reach ⟨a, [], fun _ => false⟩
  | call {F : Frame} {site : List SRoot} {args : List View} {act' : Nat} {ok' : Nat → Bool} :
      Reach F → Faithful F site args → F.act < act' →
      (∀ i, ok' i = true → argOK F.ok site i = true) → Reach ⟨act', args, ok'⟩

theorem Reach.inv {F : Frame} (h : Reach F) : Inv F := by
  induction h with
  | main a => exact inv_main a _ (fun _ => rfl)
  | call _ hf hact hok ih => exact call_inv ih hf hact hok

/-! ## Disjointness -/

/-- **Disjointness.** In a frame satisfying the invariant, an accepted
parameter's view is disjoint from every other parameter's view, whatever
their offsets and lengths. -/
theorem disjoint_of_inv {F : Frame} (hF : Inv F) {k j : Nat} (hk : F.ok k = true)
    (hjk : j ≠ k) : Disjoint (F.arg k) (F.arg j) :=
  disjoint_of_root_ne (Ne.symm (hF.apart k j hk hjk))

/-- The same, for every frame a run reaches. -/
theorem disjoint_of_reach {F : Frame} (h : Reach F) {k j : Nat} (hk : F.ok k = true)
    (hjk : j ≠ k) : Disjoint (F.arg k) (F.arg j) :=
  disjoint_of_inv h.inv hk hjk

end Goose.Noalias
