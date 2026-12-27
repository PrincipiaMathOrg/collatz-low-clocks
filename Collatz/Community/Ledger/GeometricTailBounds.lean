import Mathlib

/-!
# General geometric tail bounds

Abstract geometric-series accounting for survival / geometric-exit
conventions toward uniform gamma / StepOnS.  Explicit hypotheses only;
no census constants, no persistence claim.
-/

namespace GeometricTailBounds

/-- Finite geometric sum identity, multiplied through by `1 - r`. -/
theorem one_sub_mul_sum_range_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

/-- Partial geometric sums are bounded by `1 / (1 - r)`. -/
theorem sum_range_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have hpos : (0 : ℝ) < 1 - r := by linarith
  have h := one_sub_mul_sum_range_pow hr0 hr1 n
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [le_div_iff₀ hpos]
  nlinarith [h, hrn]

/-- Shifted finite geometric tail bound. -/
theorem shifted_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ (n + k) ≤ r ^ n / (1 - r) := by
  have hfact : ∑ k ∈ Finset.range m, r ^ (n + k)
      = r ^ n * ∑ k ∈ Finset.range m, r ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
  rw [hfact]
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  have h := sum_range_pow_le hr0 hr1 m
  calc r ^ n * ∑ k ∈ Finset.range m, r ^ k
      ≤ r ^ n * (1 / (1 - r)) := by
        exact mul_le_mul_of_nonneg_left h hrn
    _ = r ^ n / (1 - r) := by ring

/-- Powers are antitone in the exponent for `r ∈ [0, 1]`. -/
theorem pow_add_le_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n m : ℕ) :
    r ^ (n + m) ≤ r ^ n := by
  rw [pow_add]
  have h1 : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  nlinarith [h1, hrn, pow_nonneg hr0 m]

end GeometricTailBounds

#print axioms GeometricTailBounds.one_sub_mul_sum_range_pow
#print axioms GeometricTailBounds.sum_range_pow_le
#print axioms GeometricTailBounds.shifted_sum_le
#print axioms GeometricTailBounds.pow_add_le_pow
