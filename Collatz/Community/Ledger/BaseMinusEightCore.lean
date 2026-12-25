import Mathlib

namespace CollatzConjecture.BaseMinusEightCore

/-- Section 2 quadratic minimum core from n-18ad1ecf79.
Honest scope: this is the real-arithmetic minimum only. The determinant-minor,
moment, and counting interfaces of Sections 1, 3, and 4 are not formalized here. -/
theorem quad_min_three {c P N m₀ m₁ m₂ : ℝ} (hc : 0 < c) (hm₂ : 0 ≤ m₂)
    (h3 : c * N ≤ 3 * P) (hsum : m₀ + m₁ + m₂ = N) :
    c * N ^ 2 / 2 - (c * N - P) ^ 2 / (4 * c) ≤
      (c / 2) * (m₀ ^ 2 + m₁ ^ 2 + m₂ ^ 2) + P * m₁ + 2 * P * m₂ := by
  subst hsum
  have h4c : (0 : ℝ) < 4 * c := by linarith
  have key : 0 ≤ (c * (m₀ + m₁ + m₂) - P) ^ 2
      + (4 * c) * ((c / 2) * (m₀ ^ 2 + m₁ ^ 2 + m₂ ^ 2) + P * m₁ + 2 * P * m₂
        - c * (m₀ + m₁ + m₂) ^ 2 / 2) := by
    nlinarith [sq_nonneg (2 * c * m₀ - (c * (m₀ + m₁ + m₂) + P)),
      sq_nonneg (2 * c * m₁ - (c * (m₀ + m₁ + m₂) - P)),
      sq_nonneg (c * m₂),
      mul_nonneg (sub_nonneg.mpr h3) (mul_nonneg hc.le hm₂)]
  have hdiv : -((c / 2) * (m₀ ^ 2 + m₁ ^ 2 + m₂ ^ 2) + P * m₁ + 2 * P * m₂
        - c * (m₀ + m₁ + m₂) ^ 2 / 2)
      ≤ (c * (m₀ + m₁ + m₂) - P) ^ 2 / (4 * c) := by
    rw [le_div_iff₀ h4c]
    linarith [key]
  linarith [hdiv]

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 400 in
/-- Exact rational bound `log₂ 3 < 317/200`, from `3^200 < 2^317`. -/
theorem log2_three_lt : Real.logb 2 3 < 317 / 200 := by
  have hnat : 3 ^ 200 < 2 ^ 317 := by decide
  have hpow : (3 : ℝ) ^ 200 < (2 : ℝ) ^ 317 := by exact_mod_cast hnat
  have hlog : Real.log ((3 : ℝ) ^ 200) < Real.log ((2 : ℝ) ^ 317) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  show Real.log 3 / Real.log 2 < 317 / 200
  rw [div_lt_iff₀ hlog2]
  have hlog' : (200 : ℝ) * Real.log 3 < (317 : ℝ) * Real.log 2 := by
    exact_mod_cast hlog
  linarith [hlog', hlog2]

/-- Section 6 group-coefficient bound from n-18ad1ecf79. -/
theorem group_coeff_bound :
    (129 / 2 : ℝ) * (523 / 1000)
      * ((Real.logb 2 3 - 1) * (1 + (523 / 1000 + 1 / 10 ^ 9) / 2) + 1 / 10 ^ 9)
      < 25 := by
  have hβ := log2_three_lt
  linarith [hβ]

end CollatzConjecture.BaseMinusEightCore
