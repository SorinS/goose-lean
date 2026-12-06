import Goose.BCE.Cert

/-!
# Bounds-check certificates: examples in λG

Three certificates of the shapes the compiler writes, checked by `decide`,
and what they give in λG's typing.

1. A `for i in 0..a.len` header: the facts `0 ≤ i` and `i ≤ len a - 1` are
   the certificate's premises; under the path conditions the header states,
   they are valid, so `a[i]` type-checks (`index_typed_of_cert`).
2. An index of type `u32 in a`: the edges are the index type's own bounds,
   which λG discharges from the context. The certificate has no premises
   left (`idx_cert_premises`).
3. A contradiction: the facts `n ≤ 5` and `n ≥ 21` form a negative cycle,
   so the check is in code that cannot run, and any obligation holds.
-/

namespace Goose.BCE.Examples

open Goose.Core Goose.BCE

/-! ## 1. A `for` loop over a slice -/

/-- `for i in 0..a.len { a[i] }`: the header states `0 ≤ i ∧ i < len a`. -/
def forCtx : Ctx :=
  [.cond (.le (.const 0) (.var "i")), .cond (.lt (.var "i") (.len "a")),
   .bind "i" (.plain .int), .bind "a" (.plain .slice)]

/-- What `goose --bce-cert` writes for `a[i]` here, as a `Check`. -/
def forCert : Check :=
  Check.indexOf "a" "i"
    [.chain [⟨.zero, .var "i", 0, .src "for@3"⟩],
     .chain [⟨.var "i", .len "a", -1, .src "for@3"⟩]]

theorem forCert_ok : forCert.ok = true := by decide

theorem forCert_premises :
    ∀ e ∈ forCert.premises forCtx, Valid forCtx e.pred := by
  intro e he
  have : e ∈ [(⟨.zero, .var "i", 0, .src "for@3"⟩ : Edge),
              ⟨.var "i", .len "a", -1, .src "for@3"⟩] := by
    simpa [Check.premises, forCert, Check.indexOf, Path.edges, Edge.selfOK] using he
  intro ρ hρ
  simp only [forCtx, Ctx.holds, Entry.holds, Pred.denote, ITerm.denote] at hρ
  obtain ⟨h0, hlt, _⟩ := hρ
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at this
  rcases this with rfl | rfl
  · simp only [Edge.pred, Pred.denote, ITerm.denote, Base.term]
    omega
  · simp only [Edge.pred, Pred.denote, ITerm.denote, Base.term]
    omega

/-- `a[i]` type-checks under the header's conditions, by the certificate. -/
theorem forIndex_typed :
    HasType (fun _ => none) forCtx (.index (.var "a") (.var "i")) (.plain .int) :=
  index_typed_of_cert (AtomTy.var (T := .plain .slice) (by simp [forCtx]))
    (AtomTy.var (T := .plain .int) (by simp [forCtx])) forCert_ok forCert_premises

/-! ## 2. An index type -/

def idxCtx : Ctx := [.bind "i" (RType.idx "a"), .bind "a" (.plain .slice)]

/-- The compiler's certificate for `a[i]` with `i: u32 in a`: the two axioms
of the index type. -/
def idxCert : Check :=
  Check.indexOf "a" "i"
    [.chain [⟨.zero, .var "i", 0, .idx0⟩], .chain [⟨.var "i", .len "a", -1, .idxb⟩]]

theorem idxCert_ok : idxCert.ok = true := by decide

/-- λG discharges both edges from the binding `i : u32 in a`: no premise is
left to trust. -/
theorem idx_cert_premises : idxCert.premises idxCtx = [] := by decide

theorem idxIndex_typed :
    HasType (fun _ => none) idxCtx (.index (.var "a") (.var "i")) (.plain .int) :=
  index_typed_of_cert (AtomTy.var (T := .plain .slice) (by simp [idxCtx]))
    (AtomTy.var (T := RType.idx "a") (by simp [idxCtx])) idxCert_ok
    (fun e he => by
      have h : e ∈ idxCert.premises idxCtx := he
      rw [idx_cert_premises] at h
      cases h)

/-! ## 3. Unreachable code -/

/-- `n ≤ 5` and `21 ≤ n`: a cycle `n ≤ 0 + 5 ≤ n + (5 - 21)`, of weight `-16`.
The same derivation proves an index into a slice of length `0`. -/
def contraCert : Check :=
  Check.indexOf "a" "j"
    [.contra [⟨.var "n", .zero, 5, .src "entry@1"⟩, ⟨.zero, .var "n", -21, .src "cond@4"⟩],
     .contra [⟨.var "n", .zero, 5, .src "entry@1"⟩, ⟨.zero, .var "n", -21, .src "cond@4"⟩]]

theorem contraCert_ok : contraCert.ok = true := by decide

/-- A chain that does not reach its goal is rejected. -/
example : (Check.indexOf "a" "i"
    [.chain [⟨.zero, .var "i", 0, .src "for@3"⟩],
     .chain [⟨.var "i", .len "a", 0, .src "cond@5"⟩]]).ok = false := by decide

/-- A cycle of weight zero contradicts nothing, and is rejected. -/
example : (Check.indexOf "a" "j"
    [.contra [⟨.var "n", .zero, 5, .src "x"⟩, ⟨.zero, .var "n", -5, .src "y"⟩],
     .contra [⟨.var "n", .zero, 5, .src "x"⟩, ⟨.zero, .var "n", -5, .src "y"⟩]]).ok = false := by
  decide

end Goose.BCE.Examples
