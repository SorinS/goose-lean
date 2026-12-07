import Goose.Ref.Cert

/-!
# λG with a store: examples

1. **A length bound across a push** (`pushIndex`): `var a = []; a.push(5);
   let n = a.len; a[n - 1]` type-checks. The push renames `a` to a ghost
   `a0` and states `len a = len a0 + 1`; `a0` is the empty array the `var`
   made. The run returns, checked and erased.
2. **goosew's unsound removal** (docs/goosew-certificates.md, "An unsound
   removal in goosew"): `var a = []; let n = a.len; a.push(5); a[n - 1]`.
   goosew kept the alias `n == a.len` across the push and removed the
   check; the program reads `a[-1]`. Here the run goes wrong at the check
   goosew removed, in both semantics, so no typing derivation exists (`aliasPush_untypable`,
   by `soundness_ref`): after the push the context knows `n = len a0` and
   `len a = len a0 + 1`, the bridge `len a0 ≤ len a`, nothing that makes
   `n - 1` an index.
3. **A receiver re-pointed by an argument** (goosew's
   `bce_receiver_push.goose`): `r.push(change())`, where `change` re-points
   `r` at an empty array, then `r[r.len - 1]`. The receiver is evaluated
   first (spec §2), so the push goes to the old array; written in λG as
   `let p .= r; r .= b; p.push(7)`. The run goes wrong at `r[-1]`, so the
   program is untypable (`receiver_untypable`): the push's fact is about
   `p`, goosew's `#pre` name, and the rebinding renamed `r`.
-/

namespace Goose.Ref.Examples

open Goose.Core Goose.Ref

def isWrong : Outcome → Bool
  | .wrong => true
  | _ => false

theorem eq_wrong {o : Outcome} (h : isWrong o = true) : o = .wrong := by
  cases o <;> simp_all [isWrong]

def isDone : Outcome → Bool
  | .done _ => true
  | _ => false

/-- No program functions, no pure functions. -/
def P0 : Prog := fun _ => none
def Δ0 : Sigs := fun _ => none
def pe0 : PureEnv := ⟨fun _ => none, fun _ => none⟩

theorem P0_ok : ProgOK Δ0 P0 := fun _ _ h => by cases h
theorem pe0_sat : FSat pe0.φc Δ0 := fun _ _ h => by cases h

/-- A `main` whose run goes wrong has no typing derivation. -/
theorem untypable_of_wrong {main : FnDef} (hmp : main.params = []) {G : Nat → List Int} {n : Nat}
    (hw : run P0 pe0 true n (Config.init main G) = .wrong) : ¬ FnOK Δ0 P0 main :=
  fun h => soundness_ref P0_ok ⟨h, hmp⟩ pe0_sat G n hw

/-! ## 1. A length bound across a push -/

def pushIndexBody : Stmt :=
  .seq (.varArr "a" 0) (.seq (.push "a" (.int 5)) (.seq (.let_ "n" (.len (.var "a")))
    (.seq (.let_ "i" (.binop .sub (.var "n") (.int 1))) (.let_ "v" (.index (.var "a") (.var "i"))))))

def pushIndex : FnDef := ⟨[], .keep, .plain .int, pushIndexBody, .int 0⟩

example : isDone (run P0 pe0 true 12 (Config.init pushIndex fun _ => [])) = true := by decide
example : isDone (run P0 pe0 false 12 (Config.init pushIndex fun _ => [])) = true := by decide

def Ψ1 : KCtx := KCtx.set (fun _ => none) "a" ⟨.arr, [.local 0], false⟩
def Γ1 : Ctx := [.bind "a" ⟨.slice, .eq .lenvv (.const 0)⟩]
def A1 : List (Var × Var) := [("a", "a0")]
def Γ2 : Ctx :=
  .cond (.eq (.len "a") (.add (.len (gh A1 "a")) (.const 1))) :: growBridges A1 ++ rebinds Ψ1 A1 ++
    Ctx.rename A1 Γ1
def Γ3 : Ctx := .bind "n" ⟨.int, .eq .vv (Atom.var "a").lenTerm⟩ :: Γ2
def Γ4 : Ctx := .bind "i" (BinOp.resTy .sub (.var "n") (.int 1)) :: Γ3

theorem Ψ1_some {z : Var} {i : VInfo} (h : Ψ1 z = some i) : z = "a" ∧ i = ⟨.arr, [.local 0], false⟩ := by
  unfold Ψ1 KCtx.set at h
  by_cases hz : z = "a"
  · simp only [hz, ite_true, Option.some.injEq] at h; exact ⟨hz, h.symm⟩
  · simp [hz] at h

/-- **A length bound across a push**: `pushIndex` is well typed. -/
theorem pushIndex_typed : FnOK Δ0 P0 pushIndex := by
  refine ⟨List.nodup_nil, fun p hp => by simp [pushIndex] at hp, fun p hp => by simp [pushIndex] at hp,
    fun z hz => by simp [pushIndex, RType.plain, RType.fv, Pred.fv] at hz, rfl, ?_⟩
  have hfresh : ∀ (Ψ : KCtx) (Γ : Ctx) (x : Var), Ψ x = none → x ∉ Ctx.fv Γ → Fresh Ψ Γ pushIndex x :=
    fun Ψ Γ x h1 h2 => ⟨h1, h2, by simp [pushIndex, FnDef.pnames]⟩
  -- the statements, innermost last
  have s1 : STy Δ0 P0 pushIndex (initK [] 0) [] (.varArr "a" 0) Ψ1 Γ1 :=
    .varArr (hfresh _ _ _ rfl (by simp [Ctx.fv])) (fun _ _ h => by simp [initK] at h)
  have s2 : STy Δ0 P0 pushIndex Ψ1 Γ1 (.push "a" (.int 5)) Ψ1 Γ2 := by
    refine .push (R := [.local 0]) (rb := false) rfl rfl .int trivial (by simp [A1]) ?_ ?_
    · intro z i hz _
      obtain ⟨rfl, _⟩ := Ψ1_some hz
      simp [A1]
    · refine ⟨by simp [A1], by simp [A1], fun p hp => ?_, fun p hp => ?_⟩
      · simp only [A1, List.mem_singleton] at hp; subst hp
        exact ⟨_, rfl, by simp⟩
      · simp only [A1, List.mem_singleton] at hp; subst hp
        refine ⟨rfl, by simp [Γ1, Ctx.fv, Entry.fv, RType.fv, Pred.fv, ITerm.fv], by
          simp [pushIndex, FnDef.pnames], by simp [A1]⟩
  have s3 : STy Δ0 P0 pushIndex Ψ1 Γ2 (.let_ "n" (.len (.var "a"))) (Ψ1.set "n" .plain) Γ3 := by
    refine .let_ (hfresh _ _ _ rfl ?_) (.len (.var (T := .plain .slice) ?_)) rfl ?_ ?_
    · simp [Γ2, A1, gh, lookupD, growBridges, rebinds, Ctx.rename, Γ1, Ctx.fv, Entry.fv, Pred.fv,
        ITerm.fv, Entry.rename, RType.subst, Pred.subst, ITerm.subst, RType.fv, RType.plain]
    · simp [Γ2, rebinds, A1, kbase, Ψ1, KCtx.set, Kind.base]
    · simp [RType.fv, Pred.fv, ITerm.fv, Atom.lenTerm]
    · intro z hz; simp [Expr.fvs, Atom.fvs] at hz; subst hz; simp [Ψ1, KCtx.set]
  have s4 : STy Δ0 P0 pushIndex (Ψ1.set "n" .plain) Γ3 (.let_ "i" (.binop .sub (.var "n") (.int 1)))
      ((Ψ1.set "n" .plain).set "i" .plain) Γ4 := by
    refine .let_ (hfresh _ _ _ (by simp [KCtx.set, Ψ1]) ?_) (.binop (.var (T := ⟨.int, .eq .vv (Atom.var "a").lenTerm⟩) ?_) .int (fun _ _ => trivial))
      rfl ?_ ?_
    · simp [Γ3, Γ2, A1, gh, lookupD, growBridges, rebinds, Ctx.rename, Γ1, Ctx.fv, Entry.fv, Pred.fv,
        ITerm.fv, Entry.rename, RType.subst, Pred.subst, ITerm.subst, RType.fv, Atom.lenTerm, RType.plain]
    · simp [Γ3]
    · simp [BinOp.resTy, RType.fv, Pred.fv, ITerm.fv, Atom.term]
    · intro z hz; simp [Expr.fvs, Atom.fvs] at hz; subst hz; simp [KCtx.set]
  have s5 : STy Δ0 P0 pushIndex ((Ψ1.set "n" .plain).set "i" .plain) Γ4
      (.let_ "v" (.index (.var "a") (.var "i")))
      (((Ψ1.set "n" .plain).set "i" .plain).set "v" .plain) (.bind "v" (.plain .int) :: Γ4) := by
    refine .let_ (hfresh _ _ _ (by simp [KCtx.set, Ψ1]) ?_)
      (.index (.var (T := .plain .slice) ?_) (.var (T := BinOp.resTy .sub (.var "n") (.int 1)) ?_) rfl ?_)
      rfl ?_ ?_
    · simp [Γ4, Γ3, Γ2, A1, gh, lookupD, growBridges, rebinds, Ctx.rename, Γ1, Ctx.fv, Entry.fv,
        Pred.fv, ITerm.fv, Entry.rename, RType.subst, Pred.subst, ITerm.subst, RType.fv,
        Atom.lenTerm, BinOp.resTy, Atom.term, RType.plain]
    · simp [Γ4, Γ3, Γ2, rebinds, A1, kbase, Ψ1, KCtx.set, Kind.base]
    · simp [Γ4]
    · -- the bounds check: `0 ≤ i < len a`
      intro ρ hρ
      simp only [Γ4, Γ3, Γ2, Γ1, A1, gh, lookupD, growBridges, rebinds, Ctx.rename, List.map,
        Entry.rename, RType.subst, Pred.subst, ITerm.subst, Atom.term, Atom.lenTerm,
        BinOp.resTy, List.cons_append, List.nil_append, Ctx.holds, Entry.holds, RType.denote,
        Pred.denote, ITerm.denote, RType.plain, ite_true] at hρ
      simp only [inBounds, Pred.denote, ITerm.denote, Atom.term, Atom.lenTerm]
      omega
    · simp [RType.plain, RType.fv, Pred.fv]
    · intro z hz
      simp [Expr.fvs, Atom.fvs] at hz
      rcases hz with rfl | rfl <;> simp [KCtx.set, Ψ1]
  refine .cons (.seq s1 (.seq s2 (.seq s3 (.seq s4 s5)))) (.nil ⟨fun _ h => by simp [pushIndex,
    FnDef.pnames] at h, fun _ h => by simp [pushIndex, RType.plain, RType.fv, Pred.fv] at h, trivial,
    fun _ _ => ⟨rfl, trivial⟩⟩)

/-- So it never goes wrong, checked or erased, whatever the globals. -/
theorem pushIndex_sound (G : Nat → List Int) (n : Nat) :
    run P0 pe0 true n (Config.init pushIndex G) ≠ .wrong ∧
      run P0 pe0 false n (Config.init pushIndex G) ≠ .wrong :=
  ⟨soundness_ref P0_ok ⟨pushIndex_typed, rfl⟩ pe0_sat G n,
   erased_soundness_ref P0_ok ⟨pushIndex_typed, rfl⟩ pe0_sat (fun _ _ _ => rfl) G n⟩

/-! ## 2. goosew's unsound removal: an alias kept across a push -/

def aliasPushBody : Stmt :=
  .seq (.varArr "a" 0) (.seq (.let_ "n" (.len (.var "a"))) (.seq (.push "a" (.int 5))
    (.seq (.let_ "i" (.binop .sub (.var "n") (.int 1))) (.let_ "v" (.index (.var "a") (.var "i"))))))

def aliasPush : FnDef := ⟨[], .keep, .plain .int, aliasPushBody, .int 0⟩

/-- The run reaches `a[-1]`: it goes wrong at the check goosew removed, in
both semantics (the erased one keeps the bounds trap; in goosew's build,
with the check gone, the read is out of bounds). -/
theorem aliasPush_wrong :
    run P0 pe0 true 12 (Config.init aliasPush fun _ => []) = .wrong ∧
      run P0 pe0 false 12 (Config.init aliasPush fun _ => []) = .wrong :=
  ⟨eq_wrong (by decide), eq_wrong (by decide)⟩

/-- **No typing derivation exists**: the removal goosew made is not one
λG's typing can justify. -/
theorem aliasPush_untypable : ¬ FnOK Δ0 P0 aliasPush :=
  untypable_of_wrong rfl aliasPush_wrong.1

/-! ## 3. A receiver re-pointed by an argument -/

/-- `var a = [1]; var b = []; var r .= a; let p .= r; r .= b; p.push(7);
let n = r.len; r[n - 1]`. -/
def receiverBody : Stmt :=
  .seq (.varArr "a" 0) (.seq (.push "a" (.int 1)) (.seq (.varArr "b" 1) (.seq (.bindRef "r" "a" true)
    (.seq (.bindRef "p" "r" false) (.seq (.rebind "r" "b") (.seq (.push "p" (.int 7))
      (.seq (.let_ "n" (.len (.var "r"))) (.seq (.let_ "i" (.binop .sub (.var "n") (.int 1)))
        (.let_ "v" (.index (.var "r") (.var "i")))))))))))

def receiver : FnDef := ⟨[], .keep, .plain .int, receiverBody, .int 0⟩

theorem receiver_wrong :
    run P0 pe0 true 25 (Config.init receiver fun _ => []) = .wrong ∧
      run P0 pe0 false 25 (Config.init receiver fun _ => []) = .wrong :=
  ⟨eq_wrong (by decide), eq_wrong (by decide)⟩

theorem receiver_untypable : ¬ FnOK Δ0 P0 receiver :=
  untypable_of_wrong rfl receiver_wrong.1

end Goose.Ref.Examples
