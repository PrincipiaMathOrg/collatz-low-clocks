import Mathlib

namespace CollatzConjecture.FactorFivePriceExclusion

/-- Exact lower bound, recomputed: `5 * 2^69 < 3^45`. -/
theorem five_mul_two_pow_lt : 5 * 2 ^ 69 < 3 ^ 45 := by norm_num

/-- Exact upper bound, recomputed: `999 * 3^45 < 5000 * 2^69`. -/
theorem upper_bound : 999 * 3 ^ 45 < 5000 * 2 ^ 69 := by norm_num

/-- Hence the factor-five ratio `R = 3^45 / 2^69` satisfies
`5 < R < 5000 / 999`; in particular `R ≠ 5`, so a serial
composition of two such legs cannot have product exactly `25`,
and clock splits `a + b = 69`, `p + q = 45` give the same ratio
`3^(p+q) / 2^(a+b) = R`. -/
theorem ratio_bounds :
    (5 : ℚ) < 3 ^ 45 / 2 ^ 69 ∧ (3 : ℚ) ^ 45 / 2 ^ 69 < 5000 / 999 := by
  constructor
  · rw [lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ 69)]
    have h := five_mul_two_pow_lt
    have h' : (5 : ℚ) * 2 ^ 69 < 3 ^ 45 := by exact_mod_cast h
    linarith
  · rw [div_lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ 69)
      (by norm_num : (0 : ℚ) < 999)]
    have h := upper_bound
    have h' : (999 : ℚ) * 3 ^ 45 < 5000 * 2 ^ 69 := by exact_mod_cast h
    linarith

theorem ratio_ne_five : (3 : ℚ) ^ 45 / 2 ^ 69 ≠ 5 :=
  ne_of_gt ratio_bounds.1

end CollatzConjecture.FactorFivePriceExclusion
