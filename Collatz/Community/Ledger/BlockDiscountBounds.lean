import Mathlib

/-! [lean-i] Block discount bounds: block-sum nonnegativity, block
horizon monotonicity, const domination of a block, block splitting,
block <= full horizon, and block shift factorisation.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace BlockDiscountBounds

open Finset

/-- A block discounted sum of nonnegative terms at r >= 0 is nonnegative. -/
theorem block_sum_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (ha _) (pow_nonneg hr _)

/-- Block horizon monotonicity for nonnegative terms at r >= 0. -/
theorem block_sum_mono {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m : ℕ) {n p : ℕ} (h : n ≤ p) :
    ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)
      ≤ ∑ k ∈ Finset.range p, a (m + k) * r ^ (m + k) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k _ _
    exact mul_nonneg (ha _) (pow_nonneg hr _)

/-- Const domination of a block: a <= A throughout the block. -/
theorem block_sum_le_const {a : ℕ → ℝ} {A r : ℝ} (hr : 0 ≤ r) (m n : ℕ)
    (h : ∀ k ∈ Finset.range n, a (m + k) ≤ A) :
    ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)
      ≤ A * ∑ k ∈ Finset.range n, r ^ (m + k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr _)

/-- Block splitting: a block of length n + p splits at n. -/
theorem block_sum_split {a : ℕ → ℝ} {r : ℝ} (m n p : ℕ) :
    ∑ k ∈ Finset.range (n + p), a (m + k) * r ^ (m + k)
      = (∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k))
        + ∑ k ∈ Finset.range p, a (m + n + k) * r ^ (m + n + k) := by
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [show m + (n + k) = m + n + k from by omega]

/-- A block is dominated by the full horizon sum ending at m + n. -/
theorem block_sum_le_horizon {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)
      ≤ ∑ k ∈ Finset.range (m + n), a k * r ^ k := by
  rw [Finset.sum_range_add]
  have hnn : 0 ≤ ∑ k ∈ Finset.range m, a k * r ^ k :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (pow_nonneg hr k))
  linarith

/-- Block shift factorisation: pulling out r ^ m. -/
theorem block_sum_shift {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)
      = r ^ m * ∑ k ∈ Finset.range n, a (m + k) * r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

end BlockDiscountBounds
