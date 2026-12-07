import Goose.Ref.Erasure
import Goose.Noalias.Restrict

/-!
# λG with a store: `noalias` without the `Faithful` premise

Phase 2 item 4 proved that the compiler's root-class rule (`argOK`) keeps
the frame invariant down every chain of calls from `main`, *given* that its
placement of each argument is faithful to the run (`Goose.Noalias.Faithful`,
trusted). In the store semantics that premise is a theorem: the call rule
checks that a call's placement is the one its arguments' static roots give
(`site = args.map (placeArg Ψ)`), the state typing says every reference is
at one of its roots (`EnvOK.root`), and so the placement is faithful
(`call_faithful`). Every activation of a run is then one the noalias model
reaches (`reach_of_run`), and its theorems hold of real runs:

* `noalias_of_run`: a parameter the rule accepted is given storage no other
  parameter of the activation is given, so any views of the two are
  disjoint;
* `restrict_of_run`: a body run on the activation's parameters (with any
  offsets and lengths) meets C11's contract for `restrict` on it.
-/

namespace Goose.Ref

open Goose.Core

variable {Δ₀ : Sigs} {P : Prog} {pe : PureEnv}

theorem reach_of_confOK {c : Config} (hc : ConfOK Δ₀ P c) : ∀ F ∈ c.stack, Goose.Noalias.Reach F.nf := by
  obtain ⟨σ, next, stack⟩ := c
  obtain ⟨_, hs⟩ := hc
  cases stack with
  | nil => exact hs.elim
  | cons T rest => exact hs.2.2.2.2

/-- **Every activation a run reaches is reached in the noalias model**, by
calls whose placements are faithful. -/
theorem reach_of_run {main : FnDef} (hP : ProgOK Δ₀ P) (hm : MainOK Δ₀ P main) (hφ : FSat pe.φc Δ₀)
    (G : Nat → List Int) (n : Nat) {c : Config} (h : run P pe true n (Config.init main G) = .next c) :
    ∀ F ∈ c.stack, Goose.Noalias.Reach F.nf :=
  reach_of_confOK ((run_ok hP hφ n (init_ok hm G)).2 c h)

theorem nf_arg_root {F : Frame} {k : Nat} {ℓ : Loc} (h : F.pvals[k]? = some (.ref ℓ)) :
    (F.nf.arg k).root = ℓ := by
  simp [Frame.nf, Goose.Noalias.Frame.arg, List.getD_eq_getElem?_getD, h, RVal.toView]

/-- **Noalias, for real runs.** In any activation a run of a well-typed
program reaches, a parameter the noalias rule accepted refers to storage
that no other parameter refers to; so any two views of them, whatever
their offsets and lengths, are disjoint. -/
theorem noalias_of_run {main : FnDef} (hP : ProgOK Δ₀ P) (hm : MainOK Δ₀ P main)
    (hφ : FSat pe.φc Δ₀) (G : Nat → List Int) (n : Nat) {c : Config}
    (h : run P pe true n (Config.init main G) = .next c) {F : Frame} (hF : F ∈ c.stack) {k j : Nat}
    (hk : F.ok k = true) (hjk : j ≠ k) {ℓk ℓj : Loc} (hℓk : F.pvals[k]? = some (.ref ℓk))
    (hℓj : F.pvals[j]? = some (.ref ℓj)) :
    ℓj ≠ ℓk ∧ ∀ (o o' : Int) (l l' : Nat), Goose.Noalias.Disjoint ⟨ℓk, o, l⟩ ⟨ℓj, o', l'⟩ := by
  have hinv := (reach_of_run hP hm hφ G n h F hF).inv
  have hne := hinv.apart k j hk hjk
  rw [nf_arg_root hℓk, nf_arg_root hℓj] at hne
  exact ⟨hne, fun _ _ _ _ => Goose.Noalias.disjoint_of_root_ne (Ne.symm hne)⟩

/-- The frame invariant reads only the activation's number, which
parameters were accepted, and where each parameter's view is rooted. -/
theorem inv_of_roots {F F' : Goose.Noalias.Frame} (h : Goose.Noalias.Inv F) (hact : F'.act = F.act)
    (hok : F'.ok = F.ok) (hlen : F'.args.length = F.args.length)
    (hroot : ∀ i, (F'.arg i).root = (F.arg i).root) : Goose.Noalias.Inv F' := by
  refine ⟨fun j hj => ?_, fun k hk => ?_, fun k j hk hjk => ?_⟩
  · rw [hroot, hact]; exact h.older j (hlen ▸ hj)
  · rw [hroot]; exact h.isVar k (hok ▸ hk)
  · rw [hroot, hroot]; exact h.apart k j (hok ▸ hk) hjk

/-- **The `restrict` contract, for real runs.** A body (in the model of
Goose/Noalias/Restrict.lean) run on the parameters of an activation a run
reaches, through views of their storage with any offsets and lengths,
meets C11 6.7.3.1 ¶4 for every parameter the rule accepted. -/
theorem restrict_of_run {main : FnDef} (hP : ProgOK Δ₀ P) (hm : MainOK Δ₀ P main)
    (hφ : FSat pe.φc Δ₀) (G : Nat → List Int) (n : Nat) {c : Config}
    (h : run P pe true n (Config.init main G) = .next c) {F : Frame} (hF : F ∈ c.stack)
    (C : Goose.Noalias.Ctx) (hact : C.F.act = F.act) (hok : C.F.ok = F.ok)
    (hlen : C.F.args.length = F.pvals.length) (hroot : ∀ i, (C.F.arg i).root = (F.nf.arg i).root)
    {k : Nat} (hk : C.F.ok k = true) (s : Goose.Noalias.Stmt) (st : Goose.Noalias.State)
    (h0 : st.trace = []) : Goose.Noalias.RestrictOK k (s.exec C st).trace := by
  have hinv := (reach_of_run hP hm hφ G n h F hF).inv
  exact Goose.Noalias.restrict_contract
    (inv_of_roots hinv hact hok (by simpa [Frame.nf] using hlen) hroot) hk s st h0

end Goose.Ref
