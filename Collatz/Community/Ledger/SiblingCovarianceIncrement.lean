import Mathlib.Tactic

namespace CollatzConjecture.SiblingCovarianceIncrement

/-- Frontier increment identity, telescoped: if
    `B (k+1) = B k + L (k+1)` for all `k`, then
    `B G = B 0 + ∑ k in range G, L (k+1)`.
    This is an averaged identity only; no pointwise transfer to
    every orbit is claimed (critic note on the part). -/
theorem frontier_telescope {B L : ℕ → ℚ}
    (h : ∀ k, B (k + 1) = B k + L (k + 1)) (G : ℕ) :
    B G = B 0 + ∑ k ∈ Finset.range G, L (k + 1) := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [Finset.sum_range_succ, h G, ih]
    ring

/-- Increment bound form: `|L k| ≤ B (k-1)` with `B (k-1) ≥ 0`
    gives `0 ≤ B k ≤ 2 * B (k-1)` under the increment identity. -/
theorem frontier_step_bounds {B L : ℕ → ℚ} {k : ℕ}
    (h : B (k + 1) = B k + L (k + 1))
    (hL : |L (k + 1)| ≤ B k) : 0 ≤ B (k + 1) ∧ B (k + 1) ≤ 2 * B k := by
  have h1 : -B k ≤ L (k + 1) := neg_le_of_abs_le hL
  have h2 : L (k + 1) ≤ B k := le_of_abs_le hL
  constructor <;> linarith

/-- Nonnegativity propagation: frontier energy stays nonnegative
    when each increment is bounded by the previous frontier. -/
theorem frontier_nonneg {B L : ℕ → ℚ}
    (h : ∀ k, B (k + 1) = B k + L (k + 1))
    (hL : ∀ k, |L (k + 1)| ≤ B k) (h0 : 0 ≤ B 0) (G : ℕ) :
    0 ≤ B G := by
  induction G with
  | zero => exact h0
  | succ G ih => exact (frontier_step_bounds (h G) (hL G)).1

end CollatzConjecture.SiblingCovarianceIncrement
