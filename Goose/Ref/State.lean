import Goose.Ref.Rename

/-!
# λG with a store: the state typing

What a well-typed configuration is.

* **The store** (`StoreOK`): cells hold values of their type, locations of
  activations not begun yet are empty, every global is an array.
* **An activation** (`EnvOK`, `FrameWF`): each variable in scope holds what
  its kind says (a value, a reference to a cell of its type, a reference to
  an array); each reference is at one of its static roots (`RootAt`: a slot
  of this activation, the storage a parameter was given, a global); the
  view satisfies the context, ghosts existential (`Holds`); parameters keep
  the values they were given; parameter storage is older than the
  activation.
* **The stack** (`ChainOK`). While a callee runs, the caller waits with the
  context its call rule promised. The callee may change only what it may
  reach, as its modes allow: its own slots, the storage of its reference
  parameters, globals (`Frame.permOf`). `Allowed C σ` says the store has
  changed since `C` began only so. `PostOK F C` says that whatever store
  `C` may leave, and whatever result in `C`'s result refinement, `F` resumes
  well typed. And a callee's permissions are within its caller's, on what
  existed when it began, so a write anywhere up the stack is allowed for
  every activation below it.
-/

namespace Goose.Ref

open Goose.Core

/-! ## Activations -/

/-- The location existed before activation `a` began. -/
def Older (ℓ : Loc) (a : Nat) : Prop :=
  match ℓ with
  | .act b _ => b < a
  | _ => True

/-- `r` holds what kind `k` says. -/
def KindAt (σ : Store) (k : Kind) (r : RVal) : Prop :=
  match k with
  | .val => ∃ v, r = .val v
  | .cell B => ∃ ℓ v, r = .ref ℓ ∧ σ ℓ = some (.cell B v)
  | .arr => ∃ ℓ xs, r = .ref ℓ ∧ σ ℓ = some (.arr xs)

/-- Location `ℓ` is root `r` in activation `F`. -/
def RootAt (F : Frame) (ℓ : Loc) : Root → Prop
  | .local s => ℓ = .act F.act s
  | .param k => F.pvals[k]? = some (.ref ℓ)
  | .glob g => ℓ = .glob g

/-- The variables in scope, in activation `F` and store `σ`. -/
structure EnvOK (Ψ : KCtx) (Γ : Ctx) (σ : Store) (F : Frame) : Prop where
  kind : ∀ z i, Ψ z = some i → KindAt σ i.kind (F.ρ z)
  root : ∀ z i ℓ, Ψ z = some i → F.ρ z = .ref ℓ → ∃ r ∈ i.roots, RootAt F ℓ r
  holds : Holds Ψ Γ (viewEnv σ F.ρ)

/-- What holds of an activation whatever its code: parameters keep their
values, parameter storage is older than it, and it began with its own
locations empty. -/
structure FrameWF (F : Frame) : Prop where
  params : ∀ (k : Nat) (p : Var) (r : RVal), F.fn.pnames[k]? = some p → F.pvals[k]? = some r → F.ρ p = r
  plen : F.pvals.length = F.fn.params.length
  older : ∀ (k : Nat) (ℓ : Loc), F.pvals[k]? = some (.ref ℓ) → Older ℓ F.act
  entry : ∀ (m s : Nat), F.act ≤ m → F.entry (.act m s) = none

/-- Cells hold values of their type. -/
def CellsOK (σ : Store) : Prop := ∀ ℓ B v, σ ℓ = some (.cell B v) → v.hasTy B = true

structure StoreOK (σ : Store) (next : Nat) : Prop where
  cells : CellsOK σ
  fresh : ∀ m s, next ≤ m → σ (.act m s) = none
  globs : ∀ g, ∃ xs, σ (.glob g) = some (.arr xs)

/-! ## Permissions -/

/-- How an object may have changed under a mode: `keep` not at all; `grow`
a cell not at all and an array not shorter; `any` within its kind and
type. -/
def Obj.rel : Mode → Obj → Obj → Prop
  | .keep, o, o' => o' = o
  | .grow, .cell B v, o' => o' = .cell B v
  | .grow, .arr xs, o' => ∃ ys, o' = .arr ys ∧ xs.length ≤ ys.length
  | .any, .cell B _, o' => ∃ v, o' = .cell B v
  | .any, .arr _, o' => ∃ ys, o' = .arr ys

/-- The mode of the parameters given `ℓ`. -/
def pmode : List RVal → List Mode → Loc → Mode
  | r :: rs, m :: ms, ℓ => if r = .ref ℓ then m.max (pmode rs ms ℓ) else pmode rs ms ℓ
  | _, _, _ => .keep

def ownMode (a : Nat) : Loc → Mode
  | .act b _ => if b = a then .any else .keep
  | _ => .keep

def globMode (g : Mode) : Loc → Mode
  | .glob _ => g
  | _ => .keep

/-- What activation `F` may do to location `ℓ`: anything to its own slots,
what its parameters' modes allow to their storage, what its global mode
allows to globals, nothing to the rest. -/
def Frame.permOf (F : Frame) (ℓ : Loc) : Mode :=
  (ownMode F.act ℓ).max ((globMode F.fn.gmode ℓ).max (pmode F.pvals (F.fn.params.map Param.mode) ℓ))

/-- Since `F` began, the store has changed only as `F` may change it. -/
def Allowed (F : Frame) (σ : Store) : Prop :=
  ∀ ℓ o, F.entry ℓ = some o → ∃ o', σ ℓ = some o' ∧ Obj.rel (F.permOf ℓ) o o'

/-! ## Configurations -/

/-- The innermost activation: its function is well typed, and its code is
typed from a context its state satisfies. -/
def TopOK (Δ₀ : Sigs) (P : Prog) (σ : Store) (T : Frame) : Prop :=
  FnOK Δ₀ P T.fn ∧ FrameWF T ∧ ∃ Ψ Γ, EnvOK Ψ Γ σ T ∧ CodeOK Δ₀ P T.fn Ψ Γ T.code

/-- `F` waits for its callee `C`: for every store `C` may leave and every
result in `C`'s refinement, `F` resumes well typed. -/
def PostOK (Δ₀ : Sigs) (P : Prog) (F C : Frame) : Prop :=
  ∀ σ', Allowed C σ' → CellsOK σ' → ∀ v, C.fn.ret.denote (paramEnv σ' C.fn C.pvals) v →
    TopOK Δ₀ P σ' { F with ρ := F.ρ.set C.dest (.val v) }

/-- The activations below `C`, each waiting for the one above it. -/
def ChainOK (Δ₀ : Sigs) (P : Prog) (σ : Store) : Frame → List Frame → Prop
  | _, [] => True
  | C, F :: rest =>
    Allowed C σ ∧ PostOK Δ₀ P F C ∧ (∀ ℓ, (C.entry ℓ).isSome = true → (C.permOf ℓ).le (F.permOf ℓ) = true) ∧
      F.act < C.act ∧ (∀ ℓ, (F.entry ℓ).isSome = true → (C.entry ℓ).isSome = true) ∧ FrameWF F ∧
      ChainOK Δ₀ P σ F rest

/-! ## Activations as the noalias model sees them -/

/-- What a parameter points at, as a `noalias` view: its location (a value
parameter holds no pointer, and is a placeholder in static data). Only the
root matters to the noalias theorems: views of distinct allocations never
overlap, whatever their offsets and lengths. -/
def RVal.toView : RVal → Goose.Noalias.View
  | .val _ => ⟨.stat 0, 0, 0⟩
  | .ref ℓ => ⟨ℓ, 0, 0⟩

/-- An activation as a frame of the noalias model: its number, its
parameters' views, and the parameters the noalias rule accepted at its call
site. -/
def Frame.nf (F : Frame) : Goose.Noalias.Frame := ⟨F.act, F.pvals.map RVal.toView, F.ok⟩

/-- **A well-typed configuration.** The last conjunct says every activation
is one the noalias model reaches from `main` (`Goose.Noalias.Reach`). -/
def ConfOK (Δ₀ : Sigs) (P : Prog) (c : Config) : Prop :=
  StoreOK c.σ c.next ∧
  match c.stack with
  | [] => False
  | T :: rest =>
    TopOK Δ₀ P c.σ T ∧ T.act < c.next ∧
      (∀ F ∈ T :: rest, ∀ ℓ, (F.entry ℓ).isSome = true → (c.σ ℓ).isSome = true) ∧
      ChainOK Δ₀ P c.σ T rest ∧ ∀ F ∈ T :: rest, Goose.Noalias.Reach F.nf

/-! ## Modes -/

theorem Mode.le_refl (m : Mode) : m.le m = true := by cases m <;> rfl

theorem Mode.le_trans {a b c : Mode} (h₁ : a.le b = true) (h₂ : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [Mode.le, Mode.rank]

theorem Mode.le_max_left (m n : Mode) : m.le (m.max n) = true := by
  cases m <;> cases n <;> rfl

theorem Mode.le_max_right (m n : Mode) : n.le (m.max n) = true := by
  cases m <;> cases n <;> rfl

theorem Mode.max_le {m n k : Mode} (h₁ : m.le k = true) (h₂ : n.le k = true) : (m.max n).le k = true := by
  cases m <;> cases n <;> cases k <;> simp_all [Mode.le, Mode.rank, Mode.max]

theorem Mode.le_any (m : Mode) : m.le .any = true := by cases m <;> rfl

theorem Mode.keep_le (m : Mode) : Mode.keep.le m = true := by cases m <;> rfl

theorem Mode.le_keep {m : Mode} (h : m.le .keep = true) : m = .keep := by
  cases m <;> simp_all [Mode.le, Mode.rank]

theorem Obj.rel_refl : ∀ (m : Mode) (o : Obj), Obj.rel m o o
  | .keep, _ => rfl
  | .grow, .cell _ _ => rfl
  | .grow, .arr xs => ⟨xs, rfl, Nat.le_refl _⟩
  | .any, .cell _ v => ⟨v, rfl⟩
  | .any, .arr xs => ⟨xs, rfl⟩

theorem Obj.rel_mono {m n : Mode} (hmn : m.le n = true) {o o' : Obj} (h : Obj.rel m o o') :
    Obj.rel n o o' := by
  cases m <;> cases n <;> simp [Mode.le, Mode.rank] at hmn
  all_goals first
    | exact h
    | (cases o with
        | cell B v => simp only [Obj.rel] at h ⊢; subst h; first | rfl | exact ⟨v, rfl⟩
        | arr xs =>
          simp only [Obj.rel] at h ⊢
          first
            | (subst h; exact ⟨xs, rfl, Nat.le_refl _⟩)
            | (subst h; exact ⟨xs, rfl⟩)
            | (obtain ⟨ys, h1, _⟩ := h; exact ⟨ys, h1⟩))

theorem Obj.rel_trans : ∀ {m : Mode} {o o' o'' : Obj}, Obj.rel m o o' → Obj.rel m o' o'' →
    Obj.rel m o o''
  | .keep, _, _, _, h₁, h₂ => by simp only [Obj.rel] at h₁ h₂ ⊢; rw [h₂, h₁]
  | .grow, .cell B v, _, _, h₁, h₂ => by
    simp only [Obj.rel] at h₁ ⊢; subst h₁; simpa [Obj.rel] using h₂
  | .grow, .arr xs, _, _, h₁, h₂ => by
    simp only [Obj.rel] at h₁ ⊢
    obtain ⟨ys, rfl, hle⟩ := h₁
    simp only [Obj.rel] at h₂
    obtain ⟨zs, rfl, hle'⟩ := h₂
    exact ⟨zs, rfl, Nat.le_trans hle hle'⟩
  | .any, .cell B _, _, _, h₁, h₂ => by
    simp only [Obj.rel] at h₁ ⊢
    obtain ⟨v, rfl⟩ := h₁
    simpa [Obj.rel] using h₂
  | .any, .arr _, _, _, h₁, h₂ => by
    simp only [Obj.rel] at h₁ ⊢
    obtain ⟨ys, rfl⟩ := h₁
    simpa [Obj.rel] using h₂

theorem le_pmode : ∀ {rs : List RVal} {ms : List Mode} {k : Nat} {ℓ : Loc} {m : Mode},
    rs[k]? = some (.ref ℓ) → ms[k]? = some m → m.le (pmode rs ms ℓ) = true
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | r :: rs, m' :: ms, 0, ℓ, m, h₁, h₂ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    simp only [pmode, ite_true]
    exact Mode.le_max_left _ _
  | r :: rs, m' :: ms, k + 1, ℓ, m, h₁, h₂ => by
    simp only [List.getElem?_cons_succ] at h₁ h₂
    simp only [pmode]
    split
    · exact Mode.le_trans (le_pmode h₁ h₂) (Mode.le_max_right _ _)
    · exact le_pmode h₁ h₂

theorem pmode_le : ∀ {rs : List RVal} {ms : List Mode} {ℓ : Loc} {n : Mode},
    (∀ (k : Nat) (m : Mode), rs[k]? = some (.ref ℓ) → ms[k]? = some m → m.le n = true) →
      (pmode rs ms ℓ).le n = true
  | [], _, _, n, _ => Mode.keep_le n
  | _ :: _, [], _, n, _ => Mode.keep_le n
  | r :: rs, m :: ms, ℓ, n, h => by
    have ih : (pmode rs ms ℓ).le n = true :=
      pmode_le (fun k m' h₁ h₂ => h (k + 1) m' (by simpa using h₁) (by simpa using h₂))
    simp only [pmode]
    split
    · rename_i hr
      exact Mode.max_le (h 0 m (by simp [hr]) (by simp)) ih
    · exact ih

theorem params_mode_get {d : FnDef} {k : Nat} {p : Param} (h : d.params[k]? = some p) :
    (d.params.map Param.mode)[k]? = some p.mode ∧ d.modes k = p.mode := by
  simp [FnDef.modes, h]

/-- A write of mode `m` through a root that permits it, at a location the
root is, is within the activation's permission there. -/
theorem permits_le_permOf {F : Frame} {ℓ : Loc} {r : Root} {m : Mode} (hplen : F.pvals.length = F.fn.params.length)
    (hr : RootAt F ℓ r) (hp : r.permits F.fn.modes F.fn.gmode m = true) : m.le (F.permOf ℓ) = true := by
  unfold Frame.permOf
  cases r with
  | «local» s =>
    simp only [RootAt] at hr; subst hr
    simp only [ownMode, ite_true]
    exact Mode.le_trans (Mode.le_any m) (Mode.le_max_left _ _)
  | param k =>
    simp only [RootAt] at hr
    simp only [Root.permits] at hp
    have hk : k < F.fn.params.length := by
      rw [← hplen]; exact (List.getElem?_eq_some_iff.mp hr).1
    obtain ⟨p, hpk⟩ : ∃ p, F.fn.params[k]? = some p := ⟨_, List.getElem?_eq_getElem hk⟩
    obtain ⟨h1, h2⟩ := params_mode_get hpk
    rw [h2] at hp
    exact Mode.le_trans (Mode.le_trans hp (le_pmode hr h1))
      (Mode.le_trans (Mode.le_max_right _ _) (Mode.le_max_right _ _))
  | glob g =>
    simp only [RootAt] at hr; subst hr
    simp only [Root.permits] at hp
    exact Mode.le_trans hp (Mode.le_trans (Mode.le_max_left _ _) (Mode.le_max_right _ _))

/-! ## Roots -/

/-- Roots that are apart are never the same location. -/
theorem RootAt.apart {F : Frame} (hwf : FrameWF F) {ℓ : Loc} {r s : Root} (hr : RootAt F ℓ r)
    (hs : RootAt F ℓ s) (h : r.apart s = true) : False := by
  cases r <;> cases s <;> simp only [Root.apart, Bool.false_eq_true] at h <;>
    simp only [RootAt] at hr hs
  case local.local a b =>
    rw [hr] at hs
    cases hs
    exact Goose.Noalias.ne_of_bne h rfl
  case local.param a k =>
    have := hwf.older k ℓ hs
    rw [hr] at this
    simp [Older] at this
  case local.glob a g => rw [hr] at hs; cases hs
  case param.local k a =>
    have := hwf.older k ℓ hr
    rw [hs] at this
    simp [Older] at this
  case glob.local g a => rw [hr] at hs; cases hs
  case glob.glob g h' =>
    rw [hr] at hs
    cases hs
    exact Goose.Noalias.ne_of_bne h rfl

theorem rootsApart_spec {R S : List Root} (h : rootsApart R S = true) :
    ∀ r ∈ R, ∀ s ∈ S, r.apart s = true := by
  intro r hr s hs
  simp only [rootsApart, List.all_eq_true] at h
  exact h r hr s hs

/-- Two references whose roots are apart are different locations. -/
theorem loc_ne_of_apart {F : Frame} (hwf : FrameWF F) {ℓ : Loc} {R S : List Root}
    (hR : ∃ r ∈ R, RootAt F ℓ r) (hS : ∃ s ∈ S, RootAt F ℓ s) (h : rootsApart R S = true) : False := by
  obtain ⟨r, hr, hr'⟩ := hR
  obtain ⟨s, hs, hs'⟩ := hS
  exact RootAt.apart hwf hr' hs' (rootsApart_spec h r hr s hs)

/-- Every location a variable in scope refers to is live while its
activation runs (`Goose.Noalias.Loc.live`): one of its slots, older, or a
global. -/
theorem RootAt.live {F : Frame} (hwf : FrameWF F) {ℓ : Loc} {r : Root} (h : RootAt F ℓ r) :
    ℓ.live F.act := by
  cases r with
  | «local» s => simp only [RootAt] at h; subst h; exact Nat.le_refl _
  | param k =>
    simp only [RootAt] at h
    have := hwf.older k ℓ h
    cases ℓ with
    | act b _ => simp only [Older] at this; exact Nat.le_of_lt this
    | glob _ => trivial
    | stat _ => trivial
  | glob g => simp only [RootAt] at h; subst h; trivial

/-! ## Views -/

theorem RVal.view_set_other {σ : Store} {ℓ : Loc} {o : Obj} :
    ∀ (r : RVal), (∀ l, r = .ref l → l ≠ ℓ) → r.view (σ.set ℓ o) = r.view σ
  | .val _, _ => rfl
  | .ref l, h => by simp only [RVal.view, Store.set_other σ o (h l rfl)]

theorem KindAt.hasTy {σ : Store} (hc : CellsOK σ) {k : Kind} {r : RVal} (hk : k ≠ .val)
    (h : KindAt σ k r) : (r.view σ).hasTy k.base = true := by
  cases k with
  | val => exact absurd rfl hk
  | cell B =>
    obtain ⟨ℓ, v, rfl, hσ⟩ := h
    simp only [RVal.view, hσ, Obj.view, Kind.base]
    exact hc ℓ B v hσ
  | arr =>
    obtain ⟨ℓ, xs, rfl, hσ⟩ := h
    simp [RVal.view, hσ, Obj.view, Kind.base, Val.hasTy]

/-- Kinds survive a write that keeps the object's kind and type. -/
theorem KindAt.set {σ : Store} {ℓ : Loc} {o o' : Obj} (hσ : σ ℓ = some o)
    (hsame : ∀ B v, o = .cell B v → ∃ v', o' = .cell B v') (hsame' : ∀ xs, o = .arr xs → ∃ ys, o' = .arr ys)
    {k : Kind} {r : RVal} (h : KindAt σ k r) : KindAt (σ.set ℓ o') k r := by
  cases k with
  | val => exact h
  | cell B =>
    obtain ⟨l, v, rfl, hl⟩ := h
    by_cases hlℓ : l = ℓ
    · subst hlℓ
      rw [hσ] at hl
      cases hl
      obtain ⟨v', rfl⟩ := hsame B v rfl
      exact ⟨l, v', rfl, Store.set_same _ _ _⟩
    · exact ⟨l, v, rfl, by rw [Store.set_other _ _ hlℓ, hl]⟩
  | arr =>
    obtain ⟨l, xs, rfl, hl⟩ := h
    by_cases hlℓ : l = ℓ
    · subst hlℓ
      rw [hσ] at hl
      cases hl
      obtain ⟨ys, rfl⟩ := hsame' xs rfl
      exact ⟨l, ys, rfl, Store.set_same _ _ _⟩
    · exact ⟨l, xs, rfl, by rw [Store.set_other _ _ hlℓ, hl]⟩

end Goose.Ref
