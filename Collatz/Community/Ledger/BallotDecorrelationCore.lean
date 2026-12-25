import Mathlib
/-! # Joint ballot decorrelation: generic core
Pool-exhaustion claim of critic-parked lean-57801ad4b228.
Critic steer: averaged lane, no statement at every Source
parent. Only generic signed-cancellation interfaces.
No clock/dyadic identification, neither open step. -/
namespace CollatzConjecture.BallotDecorrelationCore

/-- Signed cancellation: opposite pairs sum to zero. -/
theorem pair_cancel (s : Finset ℕ) {f : ℕ → ℝ} :
    (∑ i ∈ s, f i) + (∑ i ∈ s, -f i) = 0 := by
  rw [← Finset.sum_add_distrib]
  simp

/-- Decay interface: geometric factor below 1 shrinks mass. -/
theorem decay_shrinks {x r : ℝ} (hx : 0 ≤ x) (hr : r ≤ 1)
    (hr0 : 0 ≤ r) : r * x ≤ x := by
  have h : r * x ≤ 1 * x := mul_le_mul_of_nonneg_right hr hx
  simpa using h

/-- Pooled average does not give every parent. -/
theorem pooled_not_every :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.BallotDecorrelationCore
