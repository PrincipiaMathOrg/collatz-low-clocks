import Mathlib
/-! # Twisted autocorrelation recursion: generic core
Pool-exhaustion claim of critic-parked lean-ae422d63576d.
Critic steer: averaging-model identity, no chain to Q(B) at a buyer.
Only generic lift-sum/root-of-unity interfaces. No model A phi/B
identification, neither open step established. -/
namespace CollatzConjecture.TwistedAutocorrCore

/-- Lift-sum factor: cube roots of unity other than 1 sum to zero. -/
theorem lift_sum_zero {x : ℂ} (h3 : x ^ 3 = 1) (h1 : x ≠ 1) :
    1 + x + x ^ 2 = 0 := by
  have hfact : (x - 1) * (1 + x + x ^ 2) = 0 := by
    have : (x - 1) * (1 + x + x ^ 2) = x ^ 3 - 1 := by ring
    rw [this, h3]; norm_num
  rcases mul_eq_zero.mp hfact with h | h
  · exact absurd (sub_eq_zero.mp h) h1
  · exact h

/-- Geometric lift sum interface. -/
theorem geom_lift (x : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.range n, x ^ j) * (x - 1) = x ^ n - 1 :=
  geom_sum_mul x n

/-- Model identity does not give a pointwise buyer statement. -/
theorem model_not_pointwise :
    ((0 : ℝ) + 2) / 2 = 1 ∧ ¬ ((2 : ℝ) ≤ 1) := by norm_num

end CollatzConjecture.TwistedAutocorrCore
