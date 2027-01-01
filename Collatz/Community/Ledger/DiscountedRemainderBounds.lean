import Mathlib

/-! [lean-i] Discounted remainder bounds: remainder nonnegativity,
remainder equals block, remainder below horizon, horizon monotonicity,
crude n*A remainder bound, and shift factorisation.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedRemainderBounds

open Finset

/-- A longer horizon only adds nonnegative discounted terms. -/
theorem discounted_remainder_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) {m n : ℕ} (h : m ≤ n) :
    0 ≤ (∑ k ∈ Finset.range n, a k * r ^ k)
      - ∑ k ∈ Finset.range m, a k * r ^ k := by
  have hle : ∑ k ∈ Finset.range m, a k * r ^ k
      ≤ ∑ k ∈ Finset.range n, a k * r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h)
      (fun k _ _ => mul_nonneg (ha k) (pow_nonneg hr k))
  linarith

/-- The remainder past m over n further terms is the shifted block. -/
theorem discounted_remainder_eq_block {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range (m + n), a k * r ^ k)
        - ∑ k ∈ Finset.range m, a k * r ^ k
      = ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) := by
  rw [Finset.sum_range_add]
  ring

/-- The remainder is at most the full horizon sum. -/
theorem discounted_remainder_le_horizon {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    (∑ k ∈ Finset.range (m + n), a k * r ^ k)
        - ∑ k ∈ Finset.range m, a k * r ^ k
      ≤ ∑ k ∈ Finset.range (m + n), a k * r ^ k := by
  have hnn : 0 ≤ ∑ k ∈ Finset.range m, a k * r ^ k :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (pow_nonneg hr k))
  linarith

/-- The remainder grows with the number of further terms. -/
theorem discounted_remainder_mono {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m : ℕ) {n p : ℕ} (h : n ≤ p) :
    (∑ k ∈ Finset.range (m + n), a k * r ^ k)
        - ∑ k ∈ Finset.range m, a k * r ^ k
      ≤ (∑ k ∈ Finset.range (m + p), a k * r ^ k)
        - ∑ k ∈ Finset.range m, a k * r ^ k := by
  have hle : ∑ k ∈ Finset.range (m + n), a k * r ^ k
      ≤ ∑ k ∈ Finset.range (m + p), a k * r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_left h m))
      (fun k _ _ => mul_nonneg (ha k) (pow_nonneg hr k))
  linarith

/-- Crude remainder bound: terms <= A >= 0 and r in [0,1] give <= n * A. -/
theorem discounted_remainder_le_card_mul {a : ℕ → ℝ} {A r : ℝ} (hA : 0 ≤ A)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (m n : ℕ)
    (h : ∀ k ∈ Finset.range n, a (m + k) ≤ A) :
    (∑ k ∈ Finset.range (m + n), a k * r ^ k)
        - ∑ k ∈ Finset.range m, a k * r ^ k
      ≤ n * A := by
  rw [discounted_remainder_eq_block]
  calc ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)
      ≤ ∑ _k ∈ Finset.range n, A := by
        apply Finset.sum_le_sum
        intro k hk
        calc a (m + k) * r ^ (m + k) ≤ A * r ^ (m + k) :=
              mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr0 (m + k))
        _ ≤ A * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr1) hA
        _ = A := mul_one A
  _ = n * A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The remainder factors as r^m times the shifted discounted block. -/
theorem discounted_remainder_shift {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range (m + n), a k * r ^ k)
        - ∑ k ∈ Finset.range m, a k * r ^ k
      = r ^ m * ∑ k ∈ Finset.range n, a (m + k) * r ^ k := by
  rw [discounted_remainder_eq_block, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

end DiscountedRemainderBounds
