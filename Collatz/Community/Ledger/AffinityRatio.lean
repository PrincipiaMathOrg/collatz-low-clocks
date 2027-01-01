import Mathlib.Tactic

namespace CollatzConjecture.AffinityRatio

/-- Affinity ratio telescoping: if `A (k+1) = A k * r (k+1)` then
    `A n = A 0 * ∏ k in range n, r (k+1)`. Here `r` is the expected
    alpha factor `E[alpha(a)]`; identification is explicit. -/
theorem affinity_telescope {A r : ℕ → ℚ}
    (h : ∀ k, A (k + 1) = A k * r (k + 1)) (n : ℕ) :
    A n = A 0 * ∏ k ∈ Finset.range n, r (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, h n, ih]
    ring

/-- Alpha deficit bounds form: under the explicit two-sided bound
    `(23/100) * p ≤ 1 - alpha ≤ (74/100) * p` (with `p = |phi|^2`),
    summability of deficits is equivalent to summability of `p`
    termwise comparison. Stated as partial-sum comparison. -/
theorem deficit_partial_sum_bounds {alpha p : ℕ → ℚ}
    (hlo : ∀ k, (23 / 100) * p k ≤ 1 - alpha k)
    (hhi : ∀ k, 1 - alpha k ≤ (74 / 100) * p k) (n : ℕ) :
    (23 / 100) * ∑ k ∈ Finset.range n, p k
      ≤ ∑ k ∈ Finset.range n, (1 - alpha k) ∧
    ∑ k ∈ Finset.range n, (1 - alpha k)
      ≤ (74 / 100) * ∑ k ∈ Finset.range n, p k := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hlo k)
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hhi k)

/-- Affinity is antitone when each ratio factor is in `[0,1]` and
    initial affinity is nonnegative. No summability is claimed. -/
theorem affinity_antitone {A r : ℕ → ℚ}
    (h : ∀ k, A (k + 1) = A k * r (k + 1))
    (hr : ∀ k, 0 ≤ r (k + 1) ∧ r (k + 1) ≤ 1)
    (hA : ∀ k, 0 ≤ A k) : Antitone A := by
  apply antitone_nat_of_succ_le
  intro k
  rw [h k]
  have := mul_le_mul_of_nonneg_left (hr k).2 (hA k)
  simpa using this

end CollatzConjecture.AffinityRatio
