import Goose.Core.Typing

/-!
# λG: type soundness

Soundness is stated semantically, for the total big-step evaluator: if
`Δ; Γ ⊢ e : {ν : B | p}` and `ρ ⊨ Γ`, then `e` does not go wrong (no
primitive goes wrong, no division by zero, no signed overflow, no index out
of bounds, no annotation check fails). It evaluates to a value of base type `B` that
satisfies `p` in `ρ`, or it aborts at a failed checked cast, the one
outcome a program asks for (`Res.inTy`). Phase 1 has no recursion, so every
program terminates and the big-step statement already rules out stuck
states; progress and preservation over a small-step semantics would say
the same thing in more pieces.

Main results:
* `soundness`: expressions, given functions that meet their signatures;
* `progEnv_sat`: the functions of a well-typed program meet their signatures;
* `program_soundness`: the two together.
* `program_soundness_castFree`: a program with no checked cast does not
  abort either, so it evaluates to a value of its type.
-/

namespace Goose.Core

/-! ## Denotations depend only on free variables -/

theorem ITerm.denote_congr {ρ₁ ρ₂ : Env} {v : Val} :
    ∀ (t : ITerm), (∀ y ∈ t.fv, ρ₁ y = ρ₂ y) → t.denote ρ₁ v = t.denote ρ₂ v
  | .const _, _ => rfl
  | .var x, h => by simp [ITerm.denote, h x (by simp [ITerm.fv])]
  | .vv, _ => rfl
  | .add a b, h => by
    simp only [ITerm.denote]
    rw [ITerm.denote_congr a (fun y hy => h y (by simp [ITerm.fv, hy])),
      ITerm.denote_congr b (fun y hy => h y (by simp [ITerm.fv, hy]))]
  | .sub a b, h => by
    simp only [ITerm.denote]
    rw [ITerm.denote_congr a (fun y hy => h y (by simp [ITerm.fv, hy])),
      ITerm.denote_congr b (fun y hy => h y (by simp [ITerm.fv, hy]))]
  | .mulc _ a, h | .modc _ a, h => by
    simp only [ITerm.denote]
    rw [ITerm.denote_congr a (fun y hy => h y (by simp [ITerm.fv, hy]))]
  | .mul a b, h => by
    simp only [ITerm.denote]
    rw [ITerm.denote_congr a (fun y hy => h y (by simp [ITerm.fv, hy])),
      ITerm.denote_congr b (fun y hy => h y (by simp [ITerm.fv, hy]))]
  | .len x, h => by simp [ITerm.denote, h x (by simp [ITerm.fv])]
  | .lenvv, _ => rfl

theorem Pred.denote_congr {ρ₁ ρ₂ : Env} {v : Val} :
    ∀ (p : Pred), (∀ y ∈ p.fv, ρ₁ y = ρ₂ y) → (p.denote ρ₁ v ↔ p.denote ρ₂ v)
  | .tt, _ | .ff, _ | .bvv, _ => Iff.rfl
  | .bvar x, h => by simp [Pred.denote, h x (by simp [Pred.fv])]
  | .eq a b, h | .lt a b, h | .le a b, h => by
    simp only [Pred.denote]
    rw [ITerm.denote_congr a (fun y hy => h y (by simp [Pred.fv, hy])),
      ITerm.denote_congr b (fun y hy => h y (by simp [Pred.fv, hy]))]
  | .and p q, h | .or p q, h => by
    simp only [Pred.denote]
    rw [Pred.denote_congr p (fun y hy => h y (by simp [Pred.fv, hy])),
      Pred.denote_congr q (fun y hy => h y (by simp [Pred.fv, hy]))]
  | .not p, h => by
    simp only [Pred.denote]
    rw [Pred.denote_congr p (fun y hy => h y (by simp [Pred.fv, hy]))]

/-- Frame: binding a variable that a type does not mention does not change
the type's meaning. -/
theorem RType.denote_set {T : RType} {ρ : Env} {x : Var} {w v : Val}
    (hx : x ∉ T.fv) : T.denote (ρ.set x w) v ↔ T.denote ρ v := by
  have hc : ∀ y ∈ T.pred.fv, (ρ.set x w) y = ρ y := fun y hy =>
    Env.set_other ρ w (fun h : y = x => by subst h; exact hx hy)
  unfold RType.denote
  rw [Pred.denote_congr T.pred hc]

/-- Frame for contexts: a fresh binding keeps a satisfied context satisfied. -/
theorem Ctx.holds_set {ρ : Env} {x : Var} {w : Val} :
    ∀ {Γ : Ctx}, x ∉ Ctx.fv Γ → Ctx.holds ρ Γ → Ctx.holds (ρ.set x w) Γ
  | [], _, _ => trivial
  | .bind y T :: Γ, hx, ⟨he, hΓ⟩ => by
    simp only [Ctx.fv, Entry.fv, List.mem_cons, List.mem_append, not_or] at hx
    refine ⟨?_, Ctx.holds_set hx.2 hΓ⟩
    show T.denote (ρ.set x w) (ρ.set x w y)
    rw [Env.set_other ρ w (fun h => hx.1.1 h.symm), RType.denote_set hx.1.2]
    exact he
  | .cond p :: Γ, hx, ⟨he, hΓ⟩ => by
    simp only [Ctx.fv, Entry.fv, List.mem_append, not_or] at hx
    refine ⟨?_, Ctx.holds_set hx.2 hΓ⟩
    show p.denote (ρ.set x w) (.int 0)
    have hc : ∀ y ∈ p.fv, (ρ.set x w) y = ρ y := fun y hy =>
      Env.set_other ρ w (fun h : y = x => by subst h; exact hx.1 hy)
    rw [Pred.denote_congr p hc]
    exact he

theorem Ctx.holds_mem {ρ : Env} {e : Entry} :
    ∀ {Γ : Ctx}, e ∈ Γ → Ctx.holds ρ Γ → e.holds ρ
  | _ :: _, .head _, ⟨he, _⟩ => he
  | _ :: _, .tail _ hm, ⟨_, hΓ⟩ => Ctx.holds_mem hm hΓ

/-! ## Outcomes -/

/-- An outcome in one type is in any type that contains it: values move
along the inclusion, aborts stay aborts. -/
theorem Res.inTy_mono {T₁ T₂ : RType} {ρ₁ ρ₂ : Env}
    (h : ∀ v, T₁.denote ρ₁ v → T₂.denote ρ₂ v) :
    ∀ {r : Res}, r.inTy T₁ ρ₁ → r.inTy T₂ ρ₂
  | .val v, hr => h v hr
  | .abort, _ => trivial

theorem Res.inTy_ofOption {T : RType} {ρ : Env} {o : Option Val}
    (h : ∃ v, o = some v ∧ T.denote ρ v) : (Res.ofOption o).inTy T ρ := by
  obtain ⟨v, rfl, hv⟩ := h
  exact hv

theorem Res.ne_wrong_of_inTy {T : RType} {ρ : Env} : ∀ {r : Res}, r.inTy T ρ → r ≠ .wrong
  | .val _, _ | .abort, _ => nofun

/-! ## Atoms -/

theorem AtomTy.sound {Γ : Ctx} {a : Atom} {B : BaseTy} {ρ : Env}
    (h : AtomTy Γ a B) (hρ : Ctx.holds ρ Γ) : (a.eval ρ).hasTy B = true := by
  cases h with
  | var hm => exact (Ctx.holds_mem hm hρ).1
  | int => rfl
  | word hk => exact hk
  | bool => rfl

theorem Atom.term_denote (ρ : Env) (v : Val) :
    ∀ (a : Atom), a.term.denote ρ v = (a.eval ρ).toInt
  | .var _ | .int _ | .bool _ => rfl

theorem Atom.lenTerm_denote (ρ : Env) (v : Val) :
    ∀ (a : Atom), a.lenTerm.denote ρ v = (a.eval ρ).len
  | .var _ | .int _ | .bool _ => rfl

theorem Atom.pred_denote (ρ : Env) (v : Val) :
    ∀ (a : Atom), a.pred.denote ρ v ↔ (a.eval ρ).toBool = true
  | .var _ => Iff.rfl
  | .int _ => by simp [Atom.pred, Atom.eval, Pred.denote]
  | .bool b => by cases b <;> simp [Atom.pred, Atom.eval, Pred.denote]

theorem selfTy_sound {a : Atom} {B : BaseTy} {ρ : Env} (h : (a.eval ρ).hasTy B = true) :
    (selfTy B a).denote ρ (a.eval ρ) := by
  refine ⟨h, ?_⟩
  cases B with
  | int => simp [selfTy, selfPred, Pred.denote, ITerm.denote, Atom.term_denote]
  | word => simp [selfTy, selfPred, Pred.denote, ITerm.denote, Atom.term_denote]
  | bool =>
    simp only [selfTy, selfPred]
    rw [Pred.denote_iff, Atom.pred_denote]
    exact Iff.rfl
  | slice => simp [selfTy, selfPred, Pred.denote, ITerm.denote, Atom.lenTerm_denote]

/-! ## Primitives -/

theorem binop_sound {Γ : Ctx} {op : BinOp} {a b : Atom} {ρ : Env}
    (ha : AtomTy Γ a .int) (hb : AtomTy Γ b .int) (hpre : Valid Γ (op.pre a b))
    (hρ : Ctx.holds ρ Γ) :
    ∃ v, op.eval (a.eval ρ) (b.eval ρ) = some v ∧ (op.resTy a b).denote ρ v := by
  obtain ⟨m, hm⟩ := Val.hasTy_int.1 (ha.sound hρ)
  obtain ⟨n, hn⟩ := Val.hasTy_int.1 (hb.sound hρ)
  have hpre' := hpre ρ hρ
  have ta : ∀ w, a.term.denote ρ w = m := fun w => by rw [Atom.term_denote, hm]; rfl
  have tb : ∀ w, b.term.denote ρ w = n := fun w => by rw [Atom.term_denote, hn]; rfl
  rw [hm, hn]
  cases op with
  | add => exact ⟨_, rfl, rfl, by simp [BinOp.resTy, Pred.denote, ITerm.denote, ta, tb]⟩
  | sub => exact ⟨_, rfl, rfl, by simp [BinOp.resTy, Pred.denote, ITerm.denote, ta, tb]⟩
  | mul =>
    refine ⟨_, rfl, ?_⟩
    cases a <;> cases b <;>
      simp_all [BinOp.resTy, RType.denote, Val.hasTy, Pred.denote, ITerm.denote, Atom.term, Atom.eval,
        Int.mul_comm]
  | div =>
    have hn0 : n ≠ 0 := by simpa [BinOp.pre, Pred.denote, ITerm.denote, tb] using hpre'
    exact ⟨.int (m.tdiv n), by simp [BinOp.eval, hn0],
      by simp [BinOp.resTy, RType.denote, Val.hasTy, Pred.denote]⟩
  | eq =>
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [BinOp.resTy]
    rw [Pred.denote_iff]
    simp [Pred.denote, ta, tb]
  | lt =>
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [BinOp.resTy]
    rw [Pred.denote_iff]
    simp [Pred.denote, ta, tb]
  | le =>
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [BinOp.resTy]
    rw [Pred.denote_iff]
    simp [Pred.denote, ta, tb]

/-! ## Fixed-width primitives -/

theorem IntTy.unsigned_range : ∀ {k : IntTy}, k.signed = false →
    k.min = 0 ∧ k.max = (k.modulus : Int) - 1
  | .u8, _ | .u16, _ | .u32, _ | .u64, _ => ⟨rfl, by decide⟩

theorem IntTy.signed_range : ∀ {k : IntTy}, k.signed = true →
    ∃ h : Int, 0 < h ∧ k.min = -h ∧ k.max = h - 1
  | .i8, _ => ⟨128, by decide, rfl, rfl⟩
  | .i16, _ => ⟨32768, by decide, rfl, rfl⟩
  | .i32, _ => ⟨2147483648, by decide, rfl, rfl⟩
  | .i64, _ => ⟨9223372036854775808, by decide, rfl, rfl⟩

theorem IntTy.modulus_pos (k : IntTy) : 0 < (k.modulus : Int) := by
  cases k <;> decide

/-- Signed division stays in range, except at `MIN / -1`: the quotient is
at most the dividend in absolute value, and only `-MIN` is too large. -/
theorem tdiv_range {h a b : Int} (hh : 0 < h) (ha1 : -h ≤ a) (ha2 : a ≤ h - 1)
    (hb0 : b ≠ 0) (hm : ¬(a = -h ∧ b = -1)) : -h ≤ a.tdiv b ∧ a.tdiv b ≤ h - 1 := by
  by_cases hb1 : b = 1
  · subst hb1; rw [Int.tdiv_one]; exact ⟨ha1, ha2⟩
  by_cases hbm : b = -1
  · subst hbm
    rw [Int.tdiv_neg, Int.tdiv_one]
    have : a ≠ -h := fun he => hm ⟨he, rfl⟩
    clear hm
    exact ⟨by omega, by omega⟩
  clear hm
  have hq := Int.natAbs_tdiv a b
  have h2 : 2 ≤ b.natAbs := by omega
  have hle : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left h2 (by decide)
  have : (a.tdiv b).natAbs ≤ a.natAbs / 2 := by
    rw [hq]; exact hle
  clear hq hle
  exact ⟨by omega, by omega⟩

/-- A result that the obligation keeps in range, if the type is signed, is a
value of the type: the exact value if signed, wrapped if unsigned. -/
theorem IntTy.fit_sound {k : IntTy} {x : Int}
    (hr : k.signed = true → k.min ≤ x ∧ x ≤ k.max) :
    ∃ v, k.fit true x = some v ∧ v.hasTy (.word k) = true ∧
      v.toInt = if k.signed then x else x % (k.modulus : Int) := by
  cases hs : k.signed with
  | true =>
    obtain ⟨h1, h2⟩ := hr hs
    exact ⟨.int x, by simp [IntTy.fit, hs, h1, h2], by simp [Val.hasTy, h1, h2], rfl⟩
  | false =>
    obtain ⟨hmin, hmax⟩ := IntTy.unsigned_range hs
    have hM := IntTy.modulus_pos k
    have e1 := Int.emod_nonneg x (Int.ne_of_gt hM)
    have e2 := Int.emod_lt_of_pos x hM
    refine ⟨.int (x % (k.modulus : Int)), by simp [IntTy.fit, hs], ?_, rfl⟩
    simp only [Val.hasTy, hmin, hmax, decide_eq_true_eq]
    exact ⟨e1, by omega⟩

theorem mulTerm_denote (ρ : Env) (w : Val) (a b : Atom) :
    (mulTerm a b).denote ρ w = (a.eval ρ).toInt * (b.eval ρ).toInt := by
  cases a <;> cases b <;>
    simp [mulTerm, ITerm.denote, Atom.term_denote, Atom.eval, Int.mul_comm]

/-- An arithmetic primitive on `k` whose exact result is `x`, denoted by `t`,
meets its result type `{ν:k | ν = resTerm t}` once its obligation holds. -/
theorem IntTy.arith_sound {k : IntTy} {x : Int} {t : ITerm} {ρ : Env}
    (ht : ∀ w, t.denote ρ w = x) (hpre : (k.noOverflow t).denote ρ (.int 0)) :
    ∃ v, k.fit true x = some v ∧ RType.denote ⟨.word k, .eq .vv (k.resTerm t)⟩ ρ v := by
  have hr : k.signed = true → k.min ≤ x ∧ x ≤ k.max := fun hs => by
    simp only [IntTy.noOverflow, hs, ite_true, IntTy.rangeP, Pred.denote, ITerm.denote,
      ht] at hpre
    exact hpre
  obtain ⟨v, hv, hty, hval⟩ := IntTy.fit_sound hr
  refine ⟨v, hv, hty, ?_⟩
  cases hs : k.signed <;>
    simp only [Pred.denote, ITerm.denote, IntTy.resTerm, hs, ite_true, Bool.false_eq_true,
      ite_false, ht] at hval ⊢ <;> exact hval

theorem wbinop_sound {Γ : Ctx} {k : IntTy} {op : BinOp} {a b : Atom} {ρ : Env}
    (ha : AtomTy Γ a (.word k)) (hb : AtomTy Γ b (.word k)) (hpre : Valid Γ (k.pre op a b))
    (hρ : Ctx.holds ρ Γ) :
    ∃ v, k.evalOp true op (a.eval ρ) (b.eval ρ) = some v ∧ (k.resTy op a b).denote ρ v := by
  obtain ⟨m, hm, hm1, hm2⟩ := Val.hasTy_word.1 (ha.sound hρ)
  obtain ⟨n, hn, hn1, hn2⟩ := Val.hasTy_word.1 (hb.sound hρ)
  have hpre' := hpre ρ hρ
  have ta : ∀ w, a.term.denote ρ w = m := fun w => by rw [Atom.term_denote, hm]; rfl
  have tb : ∀ w, b.term.denote ρ w = n := fun w => by rw [Atom.term_denote, hn]; rfl
  cases op with
  | add =>
    rw [hm, hn]
    exact IntTy.arith_sound (fun w => by simp [ITerm.denote, ta, tb]) hpre'
  | sub =>
    rw [hm, hn]
    exact IntTy.arith_sound (fun w => by simp [ITerm.denote, ta, tb]) hpre'
  | mul =>
    have tm : ∀ w, (mulTerm a b).denote ρ w = m * n := fun w => by
      rw [mulTerm_denote, hm, hn]; rfl
    rw [hm, hn]
    exact IntTy.arith_sound tm hpre'
  | div =>
    have hn0 : n ≠ 0 := by
      cases hs : k.signed <;>
        simp only [IntTy.pre, hs, ite_true, Bool.false_eq_true, ite_false, Pred.denote, tb]
          at hpre' <;> first | exact hpre'.1 | exact hpre'
    have hnm : ¬ (k.signed = true ∧ m = k.min ∧ n = -1) := by
      rintro ⟨hs, hmin, hneg⟩
      simp only [IntTy.pre, hs, ite_true, Pred.denote, ITerm.denote, ta, tb] at hpre'
      exact hpre'.2 ⟨hmin, hneg⟩
    have hr : k.signed = true → k.min ≤ m.tdiv n ∧ m.tdiv n ≤ k.max := fun hs => by
      obtain ⟨h, hh, hmin, hmax⟩ := IntTy.signed_range hs
      rw [hmin] at hm1 hnm
      rw [hmax] at hm2
      rw [hmin, hmax]
      exact tdiv_range hh hm1 hm2 hn0 (fun ⟨h1, h2⟩ => hnm ⟨hs, h1, h2⟩)
    obtain ⟨v, hv, hty, _⟩ := IntTy.fit_sound hr
    refine ⟨v, ?_, hty, trivial⟩
    rw [hm, hn]
    simp only [IntTy.evalOp, hn0, ite_false, hnm, hv]
  | eq =>
    rw [hm, hn]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [IntTy.resTy]
    rw [Pred.denote_iff]
    simp [Pred.denote, ta, tb]
  | lt =>
    rw [hm, hn]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [IntTy.resTy]
    rw [Pred.denote_iff]
    simp [Pred.denote, ta, tb]
  | le =>
    rw [hm, hn]
    refine ⟨_, rfl, rfl, ?_⟩
    simp only [IntTy.resTy]
    rw [Pred.denote_iff]
    simp [Pred.denote, ta, tb]

/-! ## Slices -/

theorem len_sound {Γ : Ctx} {a : Atom} {ρ : Env} (ha : AtomTy Γ a .slice)
    (hρ : Ctx.holds ρ Γ) :
    ∃ v, (a.eval ρ).length? = some v ∧ RType.denote ⟨.int, .eq .vv a.lenTerm⟩ ρ v := by
  obtain ⟨xs, hxs⟩ := Val.hasTy_slice.1 (ha.sound hρ)
  refine ⟨.int xs.length, by rw [hxs]; rfl, rfl, ?_⟩
  simp [Pred.denote, ITerm.denote, Atom.lenTerm_denote, hxs]

/-- An index proved in bounds is in bounds: `a[i]` does not go wrong. -/
theorem index_sound {Γ : Ctx} {a i : Atom} {B : BaseTy} {ρ : Env} (ha : AtomTy Γ a .slice)
    (hi : AtomTy Γ i B) (hB : B.isNum = true) (hpre : Valid Γ (inBounds a i))
    (hρ : Ctx.holds ρ Γ) :
    ∃ v, (a.eval ρ).index (i.eval ρ) = some v ∧ (RType.plain .int).denote ρ v := by
  obtain ⟨xs, hxs⟩ := Val.hasTy_slice.1 (ha.sound hρ)
  obtain ⟨n, hn⟩ := Val.hasTy_num hB (hi.sound hρ)
  have hb := hpre ρ hρ
  simp only [inBounds, Pred.denote, ITerm.denote, Atom.term_denote, Atom.lenTerm_denote, hxs,
    hn, Val.toInt_int, Val.len_slice] at hb
  have hb' : 0 ≤ n ∧ n.toNat < xs.length := ⟨hb.1, by omega⟩
  rw [hxs, hn]
  exact ⟨.int xs[n.toNat], by simp [Val.index, hb'], rfl, trivial⟩

/-! ## Substitution, for calls -/

theorem ITerm.denote_subst (σ : Var → Atom) (ρ : Env) (v : Val) :
    ∀ (t : ITerm), (t.subst σ).denote ρ v = t.denote (fun y => (σ y).eval ρ) v
  | .const _ | .vv => rfl
  | .var x => Atom.term_denote ρ v (σ x)
  | .add a b | .sub a b => by
    simp only [ITerm.subst, ITerm.denote]
    rw [ITerm.denote_subst σ ρ v a, ITerm.denote_subst σ ρ v b]
  | .mulc _ a | .modc _ a => by
    simp only [ITerm.subst, ITerm.denote]
    rw [ITerm.denote_subst σ ρ v a]
  | .mul a b => by
    simp only [ITerm.subst, ITerm.denote]
    rw [ITerm.denote_subst σ ρ v a, ITerm.denote_subst σ ρ v b]
  | .len x => Atom.lenTerm_denote ρ v (σ x)
  | .lenvv => rfl

theorem Pred.denote_subst (σ : Var → Atom) (ρ : Env) (v : Val) :
    ∀ (p : Pred), (p.subst σ).denote ρ v ↔ p.denote (fun y => (σ y).eval ρ) v
  | .tt | .ff | .bvv => Iff.rfl
  | .bvar x => Atom.pred_denote ρ v (σ x)
  | .eq a b | .lt a b | .le a b => by
    simp only [Pred.subst, Pred.denote]
    rw [ITerm.denote_subst σ ρ v a, ITerm.denote_subst σ ρ v b]
  | .and p q | .or p q => by
    simp only [Pred.subst, Pred.denote]
    rw [Pred.denote_subst σ ρ v p, Pred.denote_subst σ ρ v q]
  | .not p => by
    simp only [Pred.subst, Pred.denote]
    rw [Pred.denote_subst σ ρ v p]

theorem RType.denote_subst (σ : Var → Atom) (ρ : Env) (v : Val) (T : RType) :
    (T.subst σ).denote ρ v ↔ T.denote (fun y => (σ y).eval ρ) v := by
  unfold RType.denote RType.subst
  rw [Pred.denote_subst]

theorem lookupD_zip_map {α β : Type} (f : α → β) (d : α) :
    ∀ (xs : List Var) (as : List α) (y : Var),
      f (lookupD d (xs.zip as) y) = lookupD (f d) (xs.zip (as.map f)) y
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, a :: as, y => by
    simp only [List.zip_cons_cons, List.map_cons, lookupD]
    split
    · rfl
    · exact lookupD_zip_map f d xs as y

/-- At a call, the caller's view of the parameters (through the
substitution) is exactly the callee's starting environment. -/
theorem substOf_eval (xs : List Var) (as : List Atom) (ρ : Env) :
    (fun y => (substOf xs as y).eval ρ) = bindArgs xs (as.map (Atom.eval ρ)) := by
  funext y
  exact lookupD_zip_map (Atom.eval ρ) (.int 0) xs as y

theorem mem_zip_left {α β : Type} {x : α} {b : β} :
    ∀ {xs : List α} {bs : List β}, (x, b) ∈ xs.zip bs → x ∈ xs
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: _, _ :: _, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_zip_left h)

/-- With distinct names, `lookupD` finds each name's own entry. -/
theorem lookupD_zip_nodup {β : Type} (d : β) :
    ∀ {xs : List Var} {bs : List β} {x : Var} {b : β},
      xs.Nodup → (x, b) ∈ xs.zip bs → lookupD d (xs.zip bs) x = b
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | x₀ :: xs, b₀ :: bs, x, b, hnd, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.zip_cons_cons, lookupD]
    rw [List.nodup_cons] at hnd
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have hne : x ≠ x₀ := fun he => hnd.1 (he ▸ mem_zip_left h)
      simp only [hne, ite_false]
      exact lookupD_zip_nodup d hnd.2 h

theorem ArgsOk.length {Γ : Ctx} {σ : Var → Atom} :
    ∀ {as : List Atom} {ps : List (Var × RType)}, ArgsOk Γ σ as ps → as.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [ArgsOk.length h]

/-- The arguments of a well-typed call put the callee's parameters in their
types. -/
theorem ArgsOk.holds {Γ : Ctx} {σ : Var → Atom} {ρ : Env} {ρf : Env}
    (hρ : Ctx.holds ρ Γ) (hσ : (fun y => (σ y).eval ρ) = ρf) :
    ∀ {as : List Atom} {ps : List (Var × RType)}, ArgsOk Γ σ as ps →
      (∀ x a, (x, a) ∈ (ps.map Prod.fst).zip as → ρf x = a.eval ρ) →
      Ctx.holds ρf (ps.map fun p => .bind p.1 p.2)
  | [], [], _, _ => trivial
  | a :: as, (x, T) :: ps, ⟨hat, hsub, hrest⟩, hx => by
    refine ⟨?_, ArgsOk.holds hρ hσ hrest
      (fun y b hm => hx y b (by simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm))⟩
    show T.denote ρf (ρf x)
    rw [hx x a (by simp)]
    have h1 := hsub.2 ρ (a.eval ρ) hρ (selfTy_sound (hat.sound hρ))
    rw [RType.denote_subst, hσ] at h1
    exact h1

/-! ## Functions that meet their signatures -/

/-- `FSat φ Δ`: every function `Δ` declares is defined in `φ` and meets its
signature: on arguments that satisfy the parameter refinements it returns
a value that satisfies the result refinement, or aborts at a checked cast;
it does not go wrong. -/
def FSat (φ : FEnv) (Δ : Sigs) : Prop :=
  ∀ f s, Δ f = some s → ∀ vs : List Val, vs.length = s.params.length →
    Ctx.holds (bindArgs (s.params.map Prod.fst) vs) s.ctx →
    (φ.call f vs).inTy s.ret (bindArgs (s.params.map Prod.fst) vs)

theorem call_sound {Δ : Sigs} {φ : FEnv} (hφ : FSat φ Δ) {Γ : Ctx} {f : FName}
    {args : List Atom} {s : Sig} {ρ : Env}
    (hs : Δ f = some s) (hnd : (s.params.map Prod.fst).Nodup)
    (hargs : ArgsOk Γ (substOf (s.params.map Prod.fst) args) args s.params)
    (hρ : Ctx.holds ρ Γ) :
    (φ.call f (args.map (Atom.eval ρ))).inTy
      (s.ret.subst (substOf (s.params.map Prod.fst) args)) ρ := by
  have hσ := substOf_eval (s.params.map Prod.fst) args ρ
  have hlen : (args.map (Atom.eval ρ)).length = s.params.length := by
    simp [hargs.length]
  have hpre : Ctx.holds (bindArgs (s.params.map Prod.fst) (args.map (Atom.eval ρ))) s.ctx :=
    ArgsOk.holds hρ hσ hargs (fun x a hm => by
      rw [← hσ]
      show (substOf _ args x).eval ρ = a.eval ρ
      unfold substOf
      rw [lookupD_zip_nodup (.int 0) hnd hm])
  refine Res.inTy_mono (fun v hret => ?_) (hφ f s hs _ hlen hpre)
  rw [RType.denote_subst, hσ]
  exact hret

/-! ## Index types -/

/-- The conversion of an index `u32 in a` to its base type `u32`. -/
theorem RType.idx_sub {Γ : Ctx} {a : Var} : Sub Γ (RType.idx a) (.plain (.word .u32)) :=
  ⟨rfl, fun _ _ _ hv => ⟨hv.1, trivial⟩⟩

/-- A derived rule: a variable of type `u32 in a` indexes `a` with no further
obligation. Its type is the proof. -/
theorem HasType.index_idx {Δ : Sigs} {Γ : Ctx} {a i : Var}
    (ha : AtomTy Γ (.var a) .slice) (hi : Entry.bind i (RType.idx a) ∈ Γ) :
    HasType Δ Γ (.index (.var a) (.var i)) (.plain .int) :=
  HasType.index ha (AtomTy.var hi) rfl (fun _ hρ => (Ctx.holds_mem hi hρ).2)

/-! ## Soundness -/

/-- **Type soundness.** If `Δ; Γ ⊢ e : T`, the functions in `φ` meet the
signatures in `Δ`, and `ρ ⊨ Γ`, then `e` does not go wrong: it evaluates to
a value in `⟦T⟧ρ`, of `T`'s base type and satisfying `T`'s refinement, or
it aborts at a failed checked cast. -/
theorem soundness {Δ : Sigs} {φ : FEnv} (hφ : FSat φ Δ) {Γ : Ctx} {e : Expr} {T : RType}
    (h : HasType Δ Γ e T) : ∀ {ρ : Env}, Ctx.holds ρ Γ → (e.eval φ ρ).inTy T ρ := by
  induction h with
  | atom ha => exact fun hρ => selfTy_sound (ha.sound hρ)
  | binop ha hb hpre => exact fun hρ => Res.inTy_ofOption (binop_sound ha hb hpre hρ)
  | wbinop ha hb hpre => exact fun hρ => Res.inTy_ofOption (wbinop_sound ha hb hpre hρ)
  | @let_ Γ x e₁ e₂ T₁ T₂ _ hxΓ hx₁ hx₂ _ ih₁ ih₂ =>
    intro ρ hρ
    have h₁ := ih₁ hρ
    simp only [Expr.eval]
    split
    · rename_i v₁ he₁
      rw [he₁] at h₁
      have hρ' : Ctx.holds (ρ.set x v₁) (.bind x T₁ :: Γ) :=
        ⟨by show RType.denote _ _ (ρ.set x v₁ x); rw [Env.set_same, RType.denote_set hx₁]; exact h₁,
         Ctx.holds_set hxΓ hρ⟩
      exact Res.inTy_mono (fun v hv => (RType.denote_set hx₂).1 hv) (ih₂ hρ')
    · trivial
    · rename_i he₁
      rw [he₁] at h₁
      exact h₁.elim
  | @ite Γ c e₁ e₂ T hc _ _ ih₁ ih₂ =>
    intro ρ hρ
    obtain ⟨b, hb⟩ := Val.hasTy_bool.1 (hc.sound hρ)
    cases b with
    | true =>
      have hcond : Entry.holds ρ (.cond c.pred) := by
        show c.pred.denote ρ _; rw [Atom.pred_denote, hb]; rfl
      simp only [Expr.eval, hb]
      exact ih₁ ⟨hcond, hρ⟩
    | false =>
      have hcond : Entry.holds ρ (.cond (.not c.pred)) := by
        show ¬ c.pred.denote ρ _; rw [Atom.pred_denote, hb]; simp
      simp only [Expr.eval, hb]
      exact ih₂ ⟨hcond, hρ⟩
  | @guard Γ c eElse rest T hc _ _ ihElse ihRest =>
    intro ρ hρ
    obtain ⟨b, hb⟩ := Val.hasTy_bool.1 (hc.sound hρ)
    cases b with
    | true =>
      have hcond : Entry.holds ρ (.cond c.pred) := by
        show c.pred.denote ρ _; rw [Atom.pred_denote, hb]; rfl
      simp only [Expr.eval, hb]
      exact ihRest ⟨hcond, hρ⟩
    | false =>
      have hcond : Entry.holds ρ (.cond (.not c.pred)) := by
        show ¬ c.pred.denote ρ _; rw [Atom.pred_denote, hb]; simp
      simp only [Expr.eval, hb]
      exact ihElse ⟨hcond, hρ⟩
  | sub _ hsub ih =>
    intro ρ hρ
    exact Res.inTy_mono (fun v hv => hsub.2 ρ v hρ hv) (ih hρ)
  | @ann Γ e T _ ih =>
    intro ρ hρ
    have h₁ := ih hρ
    simp only [Expr.eval]
    split
    · rename_i v he
      rw [he] at h₁
      have hT : T.denote ρ v := h₁
      simp only [hT, ite_true]
      exact hT
    · trivial
    · rename_i he
      rw [he] at h₁
      exact h₁.elim
  | call hs hnd hargs => exact fun hρ => call_sound hφ hs hnd hargs hρ
  | len ha => exact fun hρ => Res.inTy_ofOption (len_sound ha hρ)
  | index ha hi hB hpre => exact fun hρ => Res.inTy_ofOption (index_sound ha hi hB hpre hρ)
  | @cast Γ a B T _ _ =>
    intro ρ _
    show (castTo T ρ (a.eval ρ)).inTy T ρ
    unfold castTo
    split
    · assumption
    · trivial

/-- **The functions of a well-typed program meet their signatures.** -/
theorem progEnv_sat : ∀ {P : Program}, ProgOK P → FSat (progEnv P) (progSigs P)
  | [], _ => fun _ _ hs => by simp [progSigs] at hs
  | (f, d) :: P, ⟨hP, _, hbody⟩ => by
    have ih := progEnv_sat hP
    intro g s hs vs hlen hpre
    by_cases hg : g = f
    · subst hg
      simp only [progSigs, ite_true, Option.some.injEq] at hs
      subst hs
      have hb : (d.body.eval (progEnv P) (bindArgs (d.params.map Prod.fst) vs)).inTy d.ret
          (bindArgs (d.params.map Prod.fst) vs) := soundness ih hbody hpre
      have hlen' : vs.length = d.params.length := hlen
      have hpre' : Ctx.holds (bindArgs (d.params.map Prod.fst) vs) d.sig.ctx := hpre
      simp only [FEnv.call, progEnv, FEnv.set, ite_true, FnDef.run, hlen', hpre', and_self]
      split
      · rename_i v hv
        rw [hv] at hb
        have hret : d.ret.denote (bindArgs (d.params.map Prod.fst) vs) v := hb
        simp only [hret, ite_true]
        exact hret
      · trivial
      · rename_i hv
        rw [hv] at hb
        exact hb.elim
    · simp only [progSigs, hg, ite_false] at hs
      have hcall : (progEnv ((f, d) :: P)).call g vs = (progEnv P).call g vs := by
        simp [FEnv.call, progEnv, FEnv.set, hg]
      rw [hcall]
      exact ih g s hs vs hlen hpre

/-- **Soundness for whole programs.** An expression that is well typed
against a well-typed program's signatures does not go wrong in that
program: it evaluates to a value of its type, or aborts at a checked cast. -/
theorem program_soundness {P : Program} (hP : ProgOK P) {Γ : Ctx} {e : Expr} {T : RType}
    (h : HasType (progSigs P) Γ e T) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    (e.eval (progEnv P) ρ).inTy T ρ :=
  soundness (progEnv_sat hP) h hρ

/-! ## Programs without casts -/

/-- `e` has no checked cast: it cannot abort by itself. -/
def Expr.castFree : Expr → Bool
  | .let_ _ e₁ e₂ => e₁.castFree && e₂.castFree
  | .ite _ e₁ e₂ => e₁.castFree && e₂.castFree
  | .guard _ eElse rest => eElse.castFree && rest.castFree
  | .ann e _ => e.castFree
  | .cast _ _ => false
  | .atom _ | .binop _ _ _ | .wbinop _ _ _ _ | .call _ _ | .len _ | .index _ _ => true

/-- No function body of `P` has a checked cast. -/
def Program.castFree (P : Program) : Bool := P.all fun fd => fd.2.body.castFree

/-- No call aborts. -/
def FEnv.NoAbort (φ : FEnv) : Prop := ∀ f vs, φ.call f vs ≠ .abort

theorem Res.ofOption_ne_abort : ∀ (o : Option Val), Res.ofOption o ≠ .abort
  | some _ | none => nofun

theorem Expr.eval_ne_abort {φ : FEnv} (hφ : φ.NoAbort) :
    ∀ (e : Expr) (ρ : Env), e.castFree = true → e.eval φ ρ ≠ .abort
  | .atom _, _, _ => nofun
  | .binop _ _ _, _, _ => Res.ofOption_ne_abort _
  | .wbinop _ _ _ _, _, _ => Res.ofOption_ne_abort _
  | .let_ _ e₁ e₂, ρ, hc => by
    simp only [Expr.castFree, Bool.and_eq_true] at hc
    simp only [Expr.eval]
    split
    · exact Expr.eval_ne_abort hφ e₂ _ hc.2
    · rename_i h; exact absurd h (Expr.eval_ne_abort hφ e₁ ρ hc.1)
    · nofun
  | .ite _ e₁ e₂, ρ, hc => by
    simp only [Expr.castFree, Bool.and_eq_true] at hc
    simp only [Expr.eval]
    split
    · exact Expr.eval_ne_abort hφ e₁ ρ hc.1
    · exact Expr.eval_ne_abort hφ e₂ ρ hc.2
    · nofun
  | .guard _ eElse rest, ρ, hc => by
    simp only [Expr.castFree, Bool.and_eq_true] at hc
    simp only [Expr.eval]
    split
    · exact Expr.eval_ne_abort hφ rest ρ hc.2
    · exact Expr.eval_ne_abort hφ eElse ρ hc.1
    · nofun
  | .ann e _, ρ, hc => by
    simp only [Expr.eval]
    split
    · split <;> nofun
    · rename_i h; exact absurd h (Expr.eval_ne_abort hφ e ρ hc)
    · nofun
  | .call f _, _, _ => hφ f _
  | .len _, _, _ => Res.ofOption_ne_abort _
  | .index _ _, _, _ => Res.ofOption_ne_abort _
  | .cast _ _, _, hc => absurd hc nofun

theorem progEnv_noAbort : ∀ (P : Program), P.castFree = true → (progEnv P).NoAbort
  | [], _ => fun _ _ => nofun
  | (f, d) :: P, hc => by
    simp only [Program.castFree, List.all_cons, Bool.and_eq_true] at hc
    have ih := progEnv_noAbort P hc.2
    intro g vs
    by_cases hg : g = f
    · subst hg
      simp only [FEnv.call, progEnv, FEnv.set, ite_true, FnDef.run]
      split
      · split
        · split <;> nofun
        · rename_i h; exact absurd h (Expr.eval_ne_abort ih _ _ hc.1)
        · nofun
      · nofun
    · have hcall : (progEnv ((f, d) :: P)).call g vs = (progEnv P).call g vs := by
        simp [FEnv.call, progEnv, FEnv.set, hg]
      rw [hcall]
      exact ih g vs

/-- **Soundness without casts.** In a program with no checked cast, a
well-typed expression with no checked cast evaluates to a value of its
type: it neither goes wrong nor aborts. -/
theorem program_soundness_castFree {P : Program} (hP : ProgOK P) (hPc : P.castFree = true)
    {Γ : Ctx} {e : Expr} {T : RType} (h : HasType (progSigs P) Γ e T)
    (he : e.castFree = true) {ρ : Env} (hρ : Ctx.holds ρ Γ) :
    ∃ v, e.eval (progEnv P) ρ = .val v ∧ T.denote ρ v := by
  have hs := program_soundness hP h hρ
  have hna := Expr.eval_ne_abort (progEnv_noAbort P hPc) e ρ he
  revert hs hna
  cases e.eval (progEnv P) ρ with
  | val v => exact fun hs _ => ⟨v, rfl, hs⟩
  | abort => exact fun _ hna => absurd rfl hna
  | wrong => exact fun hs _ => hs.elim

end Goose.Core
