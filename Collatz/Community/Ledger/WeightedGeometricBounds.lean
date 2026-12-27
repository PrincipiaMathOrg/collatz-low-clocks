import Mathlib

/-! [lean-i] Weighted geometric (discounted tail) bounds:
termwise domination by a constant times the geometric sum, horizon
monotonicity for nonnegative terms, single-term bound, and scaling.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence NOT established. -/

namespace WeightedGeometricBounds

open Finset

/-- Termwise domination: if a k <= A and r >= 0 then the discounted
sum is at most A times the geometric sum. -/
theorem discounted_sum_le {a : ℕ → ℝ} {A r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) (h : ∀ k ∈ Finset.range n, a k ≤ A) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ A * ∑ k ∈ Finset.range n, r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have hpow : 0 ≤ r ^ k := pow_nonneg hr k
  calc a k * r ^ k ≤ A * r ^ k :=
        mul_le_mul_of_nonneg_right (h k hk) hpow

/-- Discounted sum of nonnegative terms is monotone in the horizon. -/
theorem discounted_sum_mono_horizon {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n m : ℕ) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ k ∈ Finset.range (n + m), a k * r ^ k := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k _ _
    exact mul_nonneg (ha k) (pow_nonneg hr k)

/-- A single discounted term is at most the whole nonnegative sum. -/
theorem discounted_term_le_sum {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) {n k : ℕ} (hk : k < n) :
    a k * r ^ k ≤ ∑ j ∈ Finset.range n, a j * r ^ j := by
  apply Finset.single_le_sum (f := fun j => a j * r ^ j)
  · intro j _
    exact mul_nonneg (ha j) (pow_nonneg hr j)
  · exact Finset.mem_range.mpr hk

/-- Scaling a discounted sum. -/
theorem discounted_sum_smul {a : ℕ → ℝ} {c r : ℝ} (n : ℕ) :
    ∑ k ∈ Finset.range n, (c * a k) * r ^ k
      = c * ∑ k ∈ Finset.range n, a k * r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Constant discounted sum factors. -/
theorem discounted_const_sum {A r : ℝ} (n : ℕ) :
    ∑ k ∈ Finset.range n, A * r ^ k
      = A * ∑ k ∈ Finset.range n, r ^ k := by
  rw [Finset.mul_sum]

/-- Nonnegative discounted sum. -/
theorem discounted_sum_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, a k * r ^ k := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (ha k) (pow_nonneg hr k)

end WeightedGeometricBounds
