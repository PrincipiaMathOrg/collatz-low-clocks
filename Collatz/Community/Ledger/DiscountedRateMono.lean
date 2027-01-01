import Mathlib

/-! [lean-i] Discounted monotonicity in the discount rate: termwise and
sum monotonicity for 0 <= r <= q, geometric-sum monotonicity, and the
resulting uniform bound A/(1-q) for r <= q < 1.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedRateMono

open Finset

/-- Powers are monotone in the base for nonnegative bases. -/
theorem pow_le_pow_of_le {r q : ℝ} (hr : 0 ≤ r) (h : r ≤ q) (k : ℕ) :
    r ^ k ≤ q ^ k :=
  pow_le_pow_left₀ hr h k

/-- Discounted sum of nonnegative terms is monotone in the rate. -/
theorem discounted_sum_mono_rate {a : ℕ → ℝ} {r q : ℝ}
    (hr : 0 ≤ r) (h : r ≤ q) (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ ∑ k ∈ Finset.range n, a k * q ^ k := by
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h k) (ha k)

/-- Geometric sum is monotone in the rate. -/
theorem geom_sum_mono_rate {r q : ℝ} (hr : 0 ≤ r) (h : r ≤ q)
    (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ ∑ k ∈ Finset.range n, q ^ k := by
  apply Finset.sum_le_sum
  intro k _
  exact pow_le_pow_left₀ hr h k

/-- Uniform geometric bound for all rates r <= q < 1. -/
theorem geom_sum_le_of_le {r q : ℝ} (hr : 0 ≤ r) (h : r ≤ q)
    (hq : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - q) := by
  have hq0 : 0 ≤ q := le_trans hr h
  have hpos : 0 < 1 - q := by linarith
  have hgeom : ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ hpos]
    have h1 : (1 - q) * ∑ k ∈ Finset.range n, q ^ k = 1 - q ^ n := by
      have h := geom_sum_mul q n
      linear_combination -h
    have hpow : 0 ≤ q ^ n := pow_nonneg hq0 n
    calc (∑ k ∈ Finset.range n, q ^ k) * (1 - q)
        = (1 - q) * ∑ k ∈ Finset.range n, q ^ k := by ring
      _ = 1 - q ^ n := h1
      _ ≤ 1 := by linarith
  exact le_trans (geom_sum_mono_rate hr h n) hgeom

/-- Uniform discounted bound: a k <= A, 0 <= r <= q < 1 gives
sum <= A/(1-q) when A >= 0. -/
theorem discounted_sum_le_uniform {a : ℕ → ℝ} {A r q : ℝ}
    (hA : 0 ≤ A) (hr : 0 ≤ r) (h : r ≤ q) (hq : q < 1)
    (n : ℕ) (ha : ∀ k ∈ Finset.range n, a k ≤ A) :
    ∑ k ∈ Finset.range n, a k * r ^ k ≤ A / (1 - q) := by
  have hdom : ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ A * ∑ k ∈ Finset.range n, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_right (ha k hk) (pow_nonneg hr k)
  calc ∑ k ∈ Finset.range n, a k * r ^ k
      ≤ A * ∑ k ∈ Finset.range n, r ^ k := hdom
    _ ≤ A * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_le_of_le hr h hq n) hA
    _ = A / (1 - q) := by ring

/-- Strict rate gap gives a strict power gap at k >= 1 when r > 0. -/
theorem pow_lt_pow_of_lt {r q : ℝ} (hr : 0 < r) (h : r < q)
    {k : ℕ} (hk : k ≠ 0) :
    r ^ k < q ^ k :=
  pow_lt_pow_left₀ h (le_of_lt hr) hk

end DiscountedRateMono
