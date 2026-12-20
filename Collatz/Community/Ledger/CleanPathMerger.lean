import Collatz.Community.Ledger.MergeExtension

/-!
# Clean-path merger bridge

Abstract bridge lemma: if a predicate `P` is invariant under one step of
`T` everywhere, then `P` agrees at the two starts of any two orbit segments
that reach a common endpoint. Applied with `T = shortcutStep`, this turns a
clean-path merger `T^s(B) = T^t(9B-1) = y` with no side conditions into the
comparison `P B <-> P (9B-1)` (the `Q(B)` form on the sparse set `S`).

This proves only the conditional bridge: the existence of the merger clocks
`s, t` and endpoint `y` for actual callers, and every payment/rank obligation
around it, remain separate unproved links. Neither row-314 callback is
discharged by this file.
-/

namespace CollatzConjecture.CleanPathMerger

/-- Step invariance iterates: `P n <-> P (T^[k] n)` for every `k`. -/
theorem iff_iterate {P : ℕ → Prop} {T : ℕ → ℕ} (h : ∀ n, P n ↔ P (T n))
    (k n : ℕ) : P n ↔ P (T^[k] n) := by
  induction k generalizing n with
  | zero => exact Iff.rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (h n).trans (ih (T n))

/-- Clean-path merger bridge, abstract `P` and `T`: two orbit segments from
`B` and `9B - 1` reaching a common endpoint `y` give the comparison. -/
theorem merger_bridge {P : ℕ → Prop} {T : ℕ → ℕ} (h : ∀ n, P n ↔ P (T n))
    {B s t y : ℕ} (hs : T^[s] B = y) (ht : T^[t] (9 * B - 1) = y) :
    P B ↔ P (9 * B - 1) := by
  have h1 : P B ↔ P y := by
    rw [← hs]
    exact iff_iterate h s B
  have h2 : P (9 * B - 1) ↔ P y := by
    rw [← ht]
    exact iff_iterate h t (9 * B - 1)
  exact h1.trans h2.symm

/-- Clean-path merger bridge for the shortcut step: with
`hp : ∀ n, P n ↔ P (shortcutStep n)` and `shortcutStep^[s] B =
shortcutStep^[t] (9B - 1) = y`, conclude `P B ↔ P (9B - 1)`. -/
theorem merger_bridge_shortcutStep {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B s t y : ℕ} (hs : shortcutStep^[s] B = y)
    (ht : shortcutStep^[t] (9 * B - 1) = y) :
    P B ↔ P (9 * B - 1) :=
  merger_bridge hp hs ht

end CollatzConjecture.CleanPathMerger
