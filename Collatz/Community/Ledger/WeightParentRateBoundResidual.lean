import Mathlib

namespace CollatzConjecture.WeightParentRateBoundResidual

/-- Weight parent rate bound residual core (conditional interface):
if `weight p = rate p * p`, `rate p ≤ 2^1137`, `0 ≤ p`, then
`weight p ≤ 2^1137 * p`. Identifying Live parent/weight/rate is
unproved. -/
theorem weight_parent_rate_bound_residual
    {weight rate : ℝ → ℝ} {p : ℝ}
    (h : weight p = rate p * p)
    (hr : rate p ≤ (2 : ℝ) ^ 1137)
    (hp : 0 ≤ p) :
    weight p ≤ (2 : ℝ) ^ 1137 * p := by
  rw [h]
  exact mul_le_mul_of_nonneg_right hr hp

end CollatzConjecture.WeightParentRateBoundResidual
