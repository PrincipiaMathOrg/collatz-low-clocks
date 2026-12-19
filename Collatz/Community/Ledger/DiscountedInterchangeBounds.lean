import Mathlib

/-! [lean-i] Discounted interchange bounds: finite double-sum swap,
factorised double sum, nonnegativity, termwise monotonicity, and
constant double sum for two discount rates.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedInterchangeBounds

open Finset

/-- Finite discounted double sums interchange. -/
theorem discounted_double_swap {a : ℕ → ℕ → ℝ} {r s : ℝ} (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, a i j * r ^ j * s ^ i)
      = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, a i j * r ^ j * s ^ i :=
  Finset.sum_comm

/-- A factorised summand gives a product of discounted sums. -/
theorem discounted_double_factor {a b : ℕ → ℝ} {r s : ℝ} (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        (a j * r ^ j) * (b i * s ^ i))
      = (∑ j ∈ Finset.range n, a j * r ^ j)
        * ∑ i ∈ Finset.range m, b i * s ^ i := by
  rw [Finset.sum_mul_sum, Finset.sum_comm]

/-- Nonnegative summands give a nonnegative double sum. -/
theorem discounted_double_nonneg {a : ℕ → ℕ → ℝ} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : ∀ i j, 0 ≤ a i j) (m n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      a i j * r ^ j * s ^ i := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (mul_nonneg (ha i j) (pow_nonneg hr j))
    (pow_nonneg hs i)

/-- Termwise comparison is preserved by discounted double sums. -/
theorem discounted_double_mono {a b : ℕ → ℕ → ℝ} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : ∀ i j, a i j ≤ b i j) (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, a i j * r ^ j * s ^ i)
      ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        b i j * r ^ j * s ^ i := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h1 : a i j * r ^ j ≤ b i j * r ^ j :=
    mul_le_mul_of_nonneg_right (h i j) (pow_nonneg hr j)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hs i)

/-- A constant summand factorises as constant times both geometric
sums. -/
theorem discounted_double_const {c r s : ℝ} (m n : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, c * r ^ j * s ^ i)
      = c * (∑ j ∈ Finset.range n, r ^ j) * ∑ i ∈ Finset.range m, s ^ i := by
  have h : ∀ i ∈ Finset.range m,
      (∑ j ∈ Finset.range n, c * r ^ j * s ^ i)
        = (c * ∑ j ∈ Finset.range n, r ^ j) * s ^ i := by
    intro i _
    calc (∑ j ∈ Finset.range n, c * r ^ j * s ^ i)
        = (∑ j ∈ Finset.range n, c * r ^ j) * s ^ i := by
          rw [Finset.sum_mul]
      _ = (c * ∑ j ∈ Finset.range n, r ^ j) * s ^ i := by
          rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]

/-- An empty outer horizon gives zero. -/
theorem discounted_double_zero {a : ℕ → ℕ → ℝ} {r s : ℝ} (n : ℕ) :
    (∑ i ∈ Finset.range 0, ∑ j ∈ Finset.range n, a i j * r ^ j * s ^ i)
      = 0 := by
  simp

end DiscountedInterchangeBounds
