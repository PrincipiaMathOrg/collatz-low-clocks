import Mathlib

/-! [lean-i] DiscountedGeometricBounds: geometric discounted sums: closed-form product, unit rate, nonnegativity, horizon monotonicity, card bound, and positivity.
Named consumer: thinking-f survival/geometric-exit conventions toward
exit0/H-rate, uniform gamma/StepOnS. Abstract algebra only;
persistence/Gamma/StepOnS NOT established. -/

namespace DiscountedGeometricBounds

open Finset

/-- The geometric sum times (r - 1) is r^n - 1. -/
theorem discounted_geom_mul {r : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) * (r - 1) = r ^ n - 1 :=
  geom_sum_mul r n

/-- At unit rate the geometric sum is the horizon. -/
theorem discounted_geom_one_rate (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℝ) ^ k) = n := by
  simp

/-- Geometric sums are nonnegative for nonnegative rate. -/
theorem discounted_geom_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.range n, r ^ k :=
  Finset.sum_nonneg fun k _ => pow_nonneg hr k

/-- Geometric sums are monotone in the horizon. -/
theorem discounted_geom_mono_horizon {r : ℝ} (hr : 0 ≤ r)
    {m n : ℕ} (h : m ≤ n) :
    (∑ k ∈ Finset.range m, r ^ k)
      ≤ ∑ k ∈ Finset.range n, r ^ k :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le hx h))
    (fun k _ _ => pow_nonneg hr k)

/-- For rate in [0,1] the geometric sum is at most the horizon. -/
theorem discounted_geom_le_card {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (n : ℕ) : (∑ k ∈ Finset.range n, r ^ k) ≤ n := by
  calc (∑ k ∈ Finset.range n, r ^ k)
      ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => pow_le_one₀ h0 h1
    _ = n := by simp

/-- Geometric sums over a nonempty horizon are positive. -/
theorem discounted_geom_pos {r : ℝ} (hr : 0 < r) {n : ℕ}
    (hn : 0 < n) : 0 < ∑ k ∈ Finset.range n, r ^ k := by
  apply Finset.sum_pos (fun k _ => pow_pos hr k)
  exact ⟨0, Finset.mem_range.mpr hn⟩

end DiscountedGeometricBounds
