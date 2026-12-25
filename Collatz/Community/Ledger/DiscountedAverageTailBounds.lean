import Mathlib

/-! [lean-i] DiscountedAverageTailBounds: average tails, nonnegativity, constant bound, empty/one forms, scaling, additivity
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedAverageTailBounds

open Finset


/-- Average tails of nonnegative coefficients are nonnegative. -/
theorem discounted_averagetail_nonneg {a : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ k, 0 ≤ a k) (m n : ℕ) :
    0 ≤ (∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)) / n :=
  div_nonneg (Finset.sum_nonneg fun k _ =>
    mul_nonneg (ha _) (pow_nonneg hr _)) (Nat.cast_nonneg _)

/-- An average tail below a constant bound stays below it. -/
theorem discounted_averagetail_le_const {a : ℕ → ℝ} {A r : ℝ} {n : ℕ}
    (m : ℕ) (hn : 0 < n)
    (h : (∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)) ≤ A * n) :
    (∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)) / n ≤ A := by
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  exact h

/-- The empty average tail is zero. -/
theorem discounted_averagetail_empty {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 0, a (m + k) * r ^ (m + k)) / (0 : ℕ) = 0 := by
  simp

/-- A one-term average tail is its first term. -/
theorem discounted_averagetail_one {a : ℕ → ℝ} {r : ℝ} (m : ℕ) :
    (∑ k ∈ Finset.range 1, a (m + k) * r ^ (m + k)) / (1 : ℕ)
      = a m * r ^ m := by
  simp

/-- Scaling coefficients scales the average tail. -/
theorem discounted_averagetail_scale {a : ℕ → ℝ} {c r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (c * a (m + k)) * r ^ (m + k)) / n
      = c * ((∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)) / n) := by
  have h : (∑ k ∈ Finset.range n, (c * a (m + k)) * r ^ (m + k))
      = c * ∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h, mul_div_assoc]

/-- Average tails are additive. -/
theorem discounted_averagetail_add {a b : ℕ → ℝ} {r : ℝ} (m n : ℕ) :
    (∑ k ∈ Finset.range n, (a (m + k) + b (m + k)) * r ^ (m + k)) / n
      = ((∑ k ∈ Finset.range n, a (m + k) * r ^ (m + k)) / n)
        + (∑ k ∈ Finset.range n, b (m + k) * r ^ (m + k)) / n := by
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

end DiscountedAverageTailBounds
