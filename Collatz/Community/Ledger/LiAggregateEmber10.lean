import Mathlib

namespace CollatzConjecture.LiAggregateEmber10

/-- Weighted aggregate mean `F_L = (∑ q, W_q * Fbar_q) / (∑ q, W_q)` over
the first `n` pieces, the finite form of the L_I aggregate decomposition
(n-09401af966). -/
def weightedAvg (W F : ℕ → ℚ) (n : ℕ) : ℚ :=
  (∑ q ∈ Finset.range n, W q * F q) / (∑ q ∈ Finset.range n, W q)

/-- Support interval bounds for the weighted aggregate: if `W_q ≥ 0`,
`∑ W_q > 0`, and every `Fbar_q ∈ [lo, hi]`, then the weighted average
lies in `[lo, hi]`. -/
theorem weightedAvg_mem {W F : ℕ → ℚ} {n : ℕ} {lo hi : ℚ}
    (hW : ∀ q ∈ Finset.range n, 0 ≤ W q)
    (hWpos : 0 < ∑ q ∈ Finset.range n, W q)
    (hF : ∀ q ∈ Finset.range n, lo ≤ F q ∧ F q ≤ hi) :
    lo ≤ weightedAvg W F n ∧ weightedAvg W F n ≤ hi := by
  have hle : (∑ q ∈ Finset.range n, W q) * lo
      ≤ ∑ q ∈ Finset.range n, W q * F q := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_left (hF q hq).1 (hW q hq)
  have hge : (∑ q ∈ Finset.range n, W q * F q)
      ≤ (∑ q ∈ Finset.range n, W q) * hi := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_left (hF q hq).2 (hW q hq)
  constructor
  · unfold weightedAvg
    rw [le_div_iff₀ hWpos]
    rw [mul_comm lo]
    exact hle
  · unfold weightedAvg
    rw [div_le_iff₀ hWpos]
    rw [mul_comm hi]
    exact hge

/-- Unit-interval instance: weights `W_q ≥ 0` with positive total and
values `Fbar_q ∈ [0, 1]` give an aggregate `F_L ∈ [0, 1]`. -/
theorem weightedAvg_mem_unit {W F : ℕ → ℚ} {n : ℕ}
    (hW : ∀ q ∈ Finset.range n, 0 ≤ W q)
    (hWpos : 0 < ∑ q ∈ Finset.range n, W q)
    (hF : ∀ q ∈ Finset.range n, 0 ≤ F q ∧ F q ≤ 1) :
    0 ≤ weightedAvg W F n ∧ weightedAvg W F n ≤ 1 :=
  weightedAvg_mem hW hWpos hF

end CollatzConjecture.LiAggregateEmber10
