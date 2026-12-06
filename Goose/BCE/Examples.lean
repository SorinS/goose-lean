import Goose.BCE.Cert

/-!
# Bounds-check certificates: examples in λG

Certificates of the shapes the compilers write, checked by `decide`, and
what they give in λG's typing.

1. A `for i in 0..a.len` header: the facts `0 ≤ i` and `i ≤ len a - 1` are
   the certificate's premises; under the path conditions the header states,
   they are valid, so `a[i]` type-checks (`index_typed_of_cert`).
2. An index of type `u32 in a`: the edges are the index type's own bounds,
   which λG discharges from the context. The certificate has no premises
   left (`idx_cert_premises`).
3. A contradiction: the facts `n ≤ 5` and `n ≥ 21` form a negative cycle,
   so the check is in code that cannot run, and any obligation holds.
4. A fixed-width index: `i : u8` into a slice of at least 256 elements. The
   compiler's `ax:intrange` edges, `0 ≤ i` and `i ≤ 255`, are discharged by
   λG from the binding; only the length's premise is left
   (`u8_cert_premises`). And a record as the compiler writes it
   (`samples/12_huffman.goose:39`, a `u8` into a 256-element array), which
   given the binding has no premise left (`huffmanCert_premises`).
5. Records goosew (goose-to-wasm's compiler) writes for two unsound
   removals, which the checker rejects: a length alias `n == a.len` kept
   across `a.push(…)` (`aliasPushCert_rejected`), and a push whose receiver
   an argument re-points (`receiverCert_rejected`). Both are rejected
   because the writer names the length a fact is about as it was when the
   fact was stated; written without that, both would be accepted
   (`aliasPushFlat_ok`, `receiverFlat_ok`): the arithmetic is fine, a
   premise is false. docs/goosew-certificates.md has the details.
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
    (AtomTy.var (T := .plain .int) (by simp [forCtx])) rfl forCert_ok forCert_premises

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
    (AtomTy.var (T := RType.idx "a") (by simp [idxCtx])) rfl idxCert_ok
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

/-! ## 4. A fixed-width integer's range -/

/-- `i : u8` and `a : {ν:[]int | 256 ≤ len ν}`. -/
def u8Ctx : Ctx :=
  [.bind "i" (.plain (.word .u8)), .bind "a" ⟨.slice, .le (.const 256) .lenvv⟩]

/-- `0 ≤ i` from `u8`'s range; `i ≤ 255 ≤ len a - 1` from `u8`'s range and
the length. -/
def u8Cert : Check :=
  Check.indexOf "a" "i"
    [.chain [⟨.zero, .var "i", 0, .intrange⟩],
     .chain [⟨.var "i", .zero, 255, .intrange⟩, ⟨.zero, .len "a", -256, .src "entry@1"⟩]]

theorem u8Cert_ok : u8Cert.ok = true := by decide

/-- λG discharges both `ax:intrange` edges from `i : u8`: the one premise
left is the length's. -/
theorem u8_cert_premises :
    u8Cert.premises u8Ctx = [⟨.zero, .len "a", -256, .src "entry@1"⟩] := by decide

theorem u8Index_typed :
    HasType (fun _ => none) u8Ctx (.index (.var "a") (.var "i")) (.plain .int) :=
  index_typed_of_cert (AtomTy.var (T := ⟨.slice, .le (.const 256) .lenvv⟩) (by simp [u8Ctx]))
    (AtomTy.var (T := .plain (.word .u8)) (by simp [u8Ctx])) rfl u8Cert_ok
    (fun e he => by
      have h : e ∈ u8Cert.premises u8Ctx := he
      rw [u8_cert_premises, List.mem_singleton] at h
      subst h
      intro ρ hρ
      simp only [u8Ctx, Ctx.holds, Entry.holds, RType.denote, Pred.denote, ITerm.denote] at hρ
      have := hρ.2.1.2
      simp only [Edge.pred, Pred.denote, ITerm.denote, Base.term]
      omega)

/-- `samples/12_huffman.goose:39`: `counts[c]` with `c : u8` and `counts` of
fixed length 256, as `goose --bce-cert` writes it:
```
C 1 index 12_huffman.goose:39 main
T v:c.0#0 0
T 0 256
P
E 0 v:c.0#0 0 ax:intrange
P
E v:c.0#0 0 255 ax:intrange
```
-/
def huffmanCert : Check :=
  ⟨.index, [⟨.var "c.0#0", 0⟩, ⟨.zero, 256⟩],
    [.chain [⟨.zero, .var "c.0#0", 0, .intrange⟩],
     .chain [⟨.var "c.0#0", .zero, 255, .intrange⟩]]⟩

def huffmanCtx : Ctx := [.bind "c.0#0" (.plain (.word .u8))]

theorem huffmanCert_ok : huffmanCert.ok = true := by decide

/-- Given `c : u8`, λG discharges the whole derivation. -/
theorem huffmanCert_premises : huffmanCert.premises huffmanCtx = [] := by decide

/-- So the obligation `0 ≤ c ∧ c < 256` is valid. -/
theorem huffman_obl : Valid huffmanCtx (huffmanCert.kind.obl huffmanCert.terms) :=
  Check.sound huffmanCert_ok (fun e he => by
    have h : e ∈ huffmanCert.premises huffmanCtx := he
    rw [huffmanCert_premises] at h
    cases h)

/-! ## 5. goosew: two unsound removals, rejected -/

/-- goosew's record for `a[n - 1]` in
```
var a: i64[>..] = [];
let n = a.len;          // line 5: n == a.len
a.push(5);              // line 6: a.len >= 1
print(a[n - 1]);        // line 7: n - 1 == -1
```
The analysis keeps `n == a.len` across the push and reads `n - 1` as
`a.len - 1`. The writer names the length the alias is about as it was
before the push, `a.1#t0`, with the bridge `a#t0 ≤ a` (a push only grows),
so the alias still bounds `n` from above but no longer from below:
```
C 1 index alias_push.goose:7 main
T v:n.3 -1
T l:a.1 0
P
E 0 l:a.1 -1 len@6
E l:a.1#t0 v:n.3 0 assign@5
P
E v:n.3 l:a.1#t0 0 assign@5
E l:a.1#t0 l:a.1 0 bridge@6
```
-/
def aliasPushCert : Check :=
  ⟨.index, [⟨.var "n.3", -1⟩, ⟨.len "a.1", 0⟩],
    [.chain [⟨.zero, .len "a.1", -1, .src "len@6"⟩, ⟨.len "a.1#t0", .var "n.3", 0, .src "assign@5"⟩],
     .chain [⟨.var "n.3", .len "a.1#t0", 0, .src "assign@5"⟩, ⟨.len "a.1#t0", .len "a.1", 0, .src "bridge@6"⟩]]⟩

/-- The first chain does not link: `0 ≤ len a - 1` ends at the current
length, the alias starts at the old one. -/
theorem aliasPushCert_rejected : aliasPushCert.ok = false := by decide

/-- The same derivation with one name for the length before and after the
push: accepted. Its premise `len a ≤ n` is false after the push (`a.len` is
1, `n` is 0), and the removed check would have failed. -/
def aliasPushFlat : Check :=
  ⟨.index, [⟨.var "n.3", -1⟩, ⟨.len "a.1", 0⟩],
    [.chain [⟨.zero, .len "a.1", -1, .src "len@6"⟩, ⟨.len "a.1", .var "n.3", 0, .src "assign@5"⟩],
     .chain [⟨.var "n.3", .len "a.1", 0, .src "assign@5"⟩]]⟩

theorem aliasPushFlat_ok : aliasPushFlat.ok = true := by decide

/-- goosew's record for `r[r.len - 1]` after `r.push(change())`, where `r` is
a reference and `change` re-points it at an empty array
(`test/optimizer/bce_receiver_push.goose`), in a build without goosew's fix
for it (63e69002). The push's postcondition is about the array `r` named
before the argument ran; the writer names that length `r.4#pre36`:
```
C 1 index bce_receiver_push.goose:9 main
T l:r.4 -1
T l:r.4 0
P
E 0 l:r.4#pre36 -1 len@7
P
```
-/
def receiverCert : Check :=
  ⟨.index, [⟨.len "r.4", -1⟩, ⟨.len "r.4", 0⟩],
    [.chain [⟨.zero, .len "r.4#pre36", -1, .src "len@7"⟩], .chain []]⟩

theorem receiverCert_rejected : receiverCert.ok = false := by decide

/-- Named as the receiver's current length, the same record is accepted. -/
def receiverFlat : Check :=
  ⟨.index, [⟨.len "r.4", -1⟩, ⟨.len "r.4", 0⟩],
    [.chain [⟨.zero, .len "r.4", -1, .src "len@7"⟩], .chain []]⟩

theorem receiverFlat_ok : receiverFlat.ok = true := by decide

end Goose.BCE.Examples
