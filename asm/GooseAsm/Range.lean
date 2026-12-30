import Hiss

/-!
# hiss's `for` over a range, as a repetition

hiss translates Goose's `for i in lo..hi { ... }` to Lean's `for` over the legacy range `[0 : c]`,
`c` the number of trips (`hi.toNat - lo.toNat` for 64-bit bounds, `Hiss.rangeCount lo hi` for
narrower ones), inside `Id.run do`, its body updating the loop's state (`let mut`). That `for` is
`Std.Legacy.Range.forIn'`, defined by structural recursion on a fuel, so its equations are
available, unlike those of a `while` (`Lean.Loop.forIn`) or of a recursive function, which hiss
translates to a `partial def`: both are opaque to the kernel, and nothing can be proved about them.

Lean's own lemmas turn the `for` into a fold over `List.range'` (`Std.Legacy.Range.forIn_eq_forIn_range'`,
then `List.forIn_pure_yield_eq_foldl` for a body that always yields, in `Id`). This module takes the
rest of the way to the form a loop invariant states:

- a body that never reads its binding (a loop goose-goose counts down) is its step repeated once
  per trip, `Nat.repeat step c init` (`foldl_const`): with `i` trips done the state is `Nat.repeat
  step i init`, and one trip more is `step` of that, by definition; such a loop unrolled into turns
  of `m` trips and the trips left over runs `Nat.repeat step m` per turn (`repeat_add`);
- a body that reads its binding is a fold whose next trip is the step at the next index
  (`foldl_range'_succ`): with `i` trips done the state is the fold over `List.range' lo i`, and one
  trip more is the step at `lo + i` of that.
-/

namespace GooseAsm.Range

/-- `Nat.repeat f n` of `f b`: `f` once more, `Nat.repeat` applies it last, so the two orders agree. -/
theorem repeat_succ' {β : Type} (f : β → β) (n : Nat) (b : β) :
    Nat.repeat f n (f b) = Nat.repeat f (n + 1) b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih]

/-- `m + n` repetitions are `n`, then `m` more: a loop unrolled into turns of `m` trips each and the
trips left over (`hash_rounds`, since goose-goose B2.6) states its two loops' progress through it. -/
theorem repeat_add {β : Type} (f : β → β) (m n : Nat) (b : β) :
    Nat.repeat f (m + n) b = Nat.repeat f m (Nat.repeat f n b) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; simp only [Nat.repeat, ih]

/-- A fold that never reads the list's elements: its step repeated once per element. -/
theorem foldl_const {α β : Type} (f : β → β) (l : List α) (b : β) :
    l.foldl (fun b _ => f b) b = Nat.repeat f l.length b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, List.length_cons, repeat_succ']

/-- A fold over the `m + 1` naturals from `s`: the fold over the first `m`, then the step at `s + m`,
the next trip of a loop whose body reads its binding. -/
theorem foldl_range'_succ {β : Type} (g : β → Nat → β) (s m : Nat) (b : β) :
    (List.range' s (m + 1)).foldl g b = g ((List.range' s m).foldl g b) (s + m) := by
  rw [List.range'_concat, List.foldl_append]
  simp

end GooseAsm.Range
