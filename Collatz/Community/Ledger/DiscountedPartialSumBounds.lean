import Mathlib

/-! [lean-i] Discounted partial-sum bounds: a discounted sum at rate
r in [0,1] is dominated by the plain partial sum, hence by any uniform
partial-sum bound; conversely r^n times the partial sum is dominated by
the discounted sum over horizon n. Plus partial-sum monotonicity,
constant partial sums, and block partial sums bounded by a horizon bound.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedPartialSumBounds

open Finset

/-- Discounted sum at r in [0,1] is at most the plain partial sum. -/
theorem discounted_le_partial {a : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k * r ^ k ≤ ∑ k ∈ Finset.range n, a k := by
  apply Finset.sum_le_sum
  intro k _
  have h : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1
  calc a k * r ^ k ≤ a k * 1 := mul_le_mul_of_nonneg_left h (ha k)
  _ = a k := mul_one _

/-- A uniform partial-sum bound bounds every discounted sum, r in [0,1]. -/
theorem discounted_le_of_partial_le {a : ℕ → ℝ} {r M : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ha : ∀ k, 0 ≤ a k) (hM : ∀ n, ∑ k ∈ Finset.range n, a k ≤ M)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, a k * r ^ k ≤ M :=
  le_trans (discounted_le_partial hr0 hr1 ha n) (hM n)

/-- r^n times the partial sum is at most the discounted sum, r in [0,1]. -/
theorem pow_mul_partial_le_discounted {a : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    r ^ n * ∑ k ∈ Finset.range n, a k
      ≤ ∑ k ∈ Finset.range n, a k * r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hkn : k ≤ n := le_of_lt (Finset.mem_range.mp hk)
  have h : r ^ n ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1 hkn
  calc r ^ n * a k ≤ r ^ k * a k := mul_le_mul_of_nonneg_right h (ha k)
  _ = a k * r ^ k := by ring

/-- Partial sums of nonnegative terms are monotone in the horizon. -/
theorem partial_mono {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) {m n : ℕ}
    (h : m ≤ n) :
    ∑ k ∈ Finset.range m, a k ≤ ∑ k ∈ Finset.range n, a k := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono h
  · intro k _ _
    exact ha k

/-- Constant partial sum is n times the constant. -/
theorem partial_const (c : ℝ) (n : ℕ) :
    ∑ _k ∈ Finset.range n, c = n * c := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A block partial sum is at most the full horizon partial sum. -/
theorem block_partial_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    ∑ k ∈ Finset.range n, a (m + k) ≤ ∑ k ∈ Finset.range (m + n), a k := by
  rw [Finset.sum_range_add]
  have h : 0 ≤ ∑ k ∈ Finset.range m, a k :=
    Finset.sum_nonneg (fun k _ => ha k)
  linarith

end DiscountedPartialSumBounds
