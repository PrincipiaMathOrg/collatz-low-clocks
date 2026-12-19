import Mathlib

/-! [lean-i] Weighted geometric companion: additivity, pointwise
monotonicity, shift factorisation, absolute bound, r=0 evaluation, and
the (1-r) geometric-sum bound for 0 <= r < 1.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace WeightedGeometricCompanion

open Finset

/-- Additivity of the discounted sum. -/
theorem discounted_sum_add {a b : ℕ → ℝ} {r : ℝ} (n : ℕ) :
    ∑ k ∈ Finset.range n, (a k + b k) * r ^ k
      = (∑ k ∈ Finset.range n, a k * r ^ k)
        + ∑ k ∈ Finset.range n, b k * r ^ k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Pointwise monotonicity of the discounted sum for r >= 0. -/
theorem discounted_sum_le_of_le {a b : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) (h : ∀ k ∈ Finset.range n, a k ≤ b k) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ k ∈ Finset.range n, b k * r ^ k := by
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_right (h k hk) (pow_nonneg hr k)

/-- Shift factorisation: a discounted tail starting at m factors out r^m. -/
theorem discounted_sum_shift {a : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    ∑ k ∈ Finset.range n, a (k + m) * r ^ (k + m)
      = r ^ m * ∑ k ∈ Finset.range n, a (k + m) * r ^ k := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

/-- Absolute bound for the discounted sum when r >= 0. -/
theorem discounted_sum_abs_le {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) :
    |∑ k ∈ Finset.range n, a k * r ^ k|
      ≤ ∑ k ∈ Finset.range n, |a k| * r ^ k := by
  calc |∑ k ∈ Finset.range n, a k * r ^ k|
      ≤ ∑ k ∈ Finset.range n, |a k * r ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range n, |a k| * r ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [abs_mul, abs_pow, abs_of_nonneg hr]

/-- At r = 0 only the k = 0 term survives (for n >= 1). -/
theorem discounted_sum_zero_r {a : ℕ → ℝ} {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.range n, a k * (0 : ℝ) ^ k = a 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [zero_pow hk]
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr hn) h

/-- (1 - r) times the geometric sum is at most 1 for 0 <= r. -/
theorem one_sub_mul_geom_sum_le_one {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, r ^ k ≤ 1 := by
  have h : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
    have h := geom_sum_mul r n
    linear_combination -h
  rw [h]
  have hpow : 0 ≤ r ^ n := pow_nonneg hr n
  linarith

/-- Geometric sum bound for 0 <= r < 1. -/
theorem geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos]
  calc (∑ k ∈ Finset.range n, r ^ k) * (1 - r)
      = (1 - r) * ∑ k ∈ Finset.range n, r ^ k := by ring
    _ ≤ 1 := one_sub_mul_geom_sum_le_one hr0 n

/-- Constant discounted sum bound for A >= 0 and 0 <= r < 1. -/
theorem discounted_const_sum_le {A r : ℝ} (hA : 0 ≤ A)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    A * ∑ k ∈ Finset.range n, r ^ k ≤ A / (1 - r) := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (geom_sum_le hr0 hr1 n) hA

end WeightedGeometricCompanion
