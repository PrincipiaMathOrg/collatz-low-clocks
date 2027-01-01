import Mathlib

namespace CollatzConjecture.WeightParentRateBound1137

/-- Weight parent rate bound core (conditional interface): if
`weight = rate * parent`, `0 < rate ≤ 2^1137`, `0 ≤ parent`, then
`weight ≤ 2^1137 * parent` and `0 ≤ weight`. Identifying Live
parent/weight/rate is unproved. -/
theorem weight_parent_rate_bound {weight parent rate : ℝ}
    (h : weight = rate * parent)
    (hr0 : 0 < rate) (hr : rate ≤ (2 : ℝ) ^ 1137)
    (hp : 0 ≤ parent) :
    weight ≤ (2 : ℝ) ^ 1137 * parent ∧ 0 ≤ weight := by
  constructor
  · rw [h]; exact mul_le_mul_of_nonneg_right hr hp
  · rw [h]; exact mul_nonneg hr0.le hp

end CollatzConjecture.WeightParentRateBound1137
