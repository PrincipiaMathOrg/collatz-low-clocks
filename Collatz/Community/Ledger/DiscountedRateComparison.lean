import Mathlib

/-! [lean-i] Discounted rate comparison: rate monotonicity, first-term
lower bound, crude horizon bound n*A, geometric partial sum <= n,
first-term-plus-shifted-tail decomposition, and r * sum <= sum at r <= 1.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedRateComparison

open Finset

/-- Rate monotonicity for nonnegative terms. -/
theorem discounted_sum_mono_rate {a : ℕ → ℝ} {r s : ℝ} (ha : ∀ k, 0 ≤ a k)
    (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ k ∈ Finset.range n, a k * s ^ k := by
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs k) (ha k)

/-- The first term alone lower-bounds a nonnegative discounted sum. -/
theorem first_term_le_discounted_sum {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) {n : ℕ} (hn : 1 ≤ n) :
    a 0 ≤ ∑ k ∈ Finset.range n, a k * r ^ k := by
  have h := Finset.single_le_sum (f := fun k => a k * r ^ k)
    (fun k _ => mul_nonneg (ha k) (pow_nonneg hr k))
    (Finset.mem_range.mpr hn)
  simpa using h

/-- Crude horizon bound: terms <= A >= 0 and r in [0,1] give sum <= n * A. -/
theorem discounted_sum_le_card_mul {a : ℕ → ℝ} {A r : ℝ} (hA : 0 ≤ A)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) (h : ∀ k ∈ Finset.range n, a k ≤ A) :
    ∑ k ∈ Finset.range n, a k * r ^ k ≤ n * A := by
  calc ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ _k ∈ Finset.range n, A := by
        apply Finset.sum_le_sum
        intro k hk
        calc a k * r ^ k ≤ A * r ^ k :=
              mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr0 k)
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hA
        _ = A := mul_one A
  _ = n * A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A geometric partial sum at r in [0,1] is at most the horizon. -/
theorem geom_partial_le_card {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ n := by
  calc ∑ k ∈ Finset.range n, r ^ k
      ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => pow_le_one₀ hr0 hr1)
  _ = n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- First term plus r times the shifted tail. -/
theorem discounted_sum_first_add_shift {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), a k * r ^ k
      = a 0 + r * ∑ k ∈ Finset.range m, a (k + 1) * r ^ k := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  rw [add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ]
    ring

/-- Discounting once more only shrinks a nonnegative sum at r <= 1. -/
theorem mul_rate_discounted_sum_le {a : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    r * ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ k ∈ Finset.range n, a k * r ^ k := by
  have hnn : 0 ≤ ∑ k ∈ Finset.range n, a k * r ^ k :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (pow_nonneg hr0 k))
  calc r * ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ 1 * ∑ k ∈ Finset.range n, a k * r ^ k :=
        mul_le_mul_of_nonneg_right hr1 hnn
  _ = ∑ k ∈ Finset.range n, a k * r ^ k := one_mul _

end DiscountedRateComparison
