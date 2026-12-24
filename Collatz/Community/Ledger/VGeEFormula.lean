import Mathlib

namespace CollatzConjecture.VGeEFormula

/- Abstract exact arithmetic for the fifth tournament path comparison
`e(V) - e(E)`. The deficit-model identification of the displayed
expression with `e(V) - e(E)` is an explicit hypothesis of the caller;
this file proves the real inequality itself. -/

/-- The bracket factor is nonnegative for `2/3 ≤ c < 2` and `g ≥ 1`,
splitting on whether `rho = 2^g * (2/3)^h` is at least 1. -/
theorem bracket_nonneg {c : ℝ} {g h : ℕ}
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) (hg : 1 ≤ g) :
    0 ≤ c * ((2 : ℝ) ^ g - 1)
      + ((2 - c) / 2) * ((2 : ℝ) ^ g * (2 / 3 : ℝ) ^ h - 1) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have h2c : (0 : ℝ) < 2 - c := by linarith
  have hA : (2 : ℝ) ≤ (2 : ℝ) ^ g := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ g :=
        pow_le_pow_right₀ (by norm_num) hg
  have hr0 : (0 : ℝ) < (2 / 3 : ℝ) ^ h := by positivity
  have hrho0 : (0 : ℝ) < (2 : ℝ) ^ g * (2 / 3 : ℝ) ^ h := by positivity
  by_cases hrho : 1 ≤ (2 : ℝ) ^ g * (2 / 3 : ℝ) ^ h
  · have h1 : (0 : ℝ) ≤ c * ((2 : ℝ) ^ g - 1) := by
      apply mul_nonneg hc0.le
      linarith
    have h2 : (0 : ℝ) ≤ ((2 - c) / 2)
        * ((2 : ℝ) ^ g * (2 / 3 : ℝ) ^ h - 1) := by
      apply mul_nonneg (by linarith)
      linarith
    linarith
  · push_neg at hrho
    have h1 : c ≤ c * ((2 : ℝ) ^ g - 1) := by
      have : c * 1 ≤ c * ((2 : ℝ) ^ g - 1) := by
        apply mul_le_mul_of_nonneg_left _ hc0.le
        linarith
      simpa using this
    have h2 : -((2 - c) / 2) < ((2 - c) / 2)
        * ((2 : ℝ) ^ g * (2 / 3 : ℝ) ^ h - 1) := by
      have hcoeff : (0 : ℝ) < (2 - c) / 2 := by linarith
      have : ((2 - c) / 2) * (-1)
          < ((2 - c) / 2) * ((2 : ℝ) ^ g * (2 / 3 : ℝ) ^ h - 1) := by
        apply mul_lt_mul_of_pos_left _ hcoeff
        linarith
      linarith
    have h3 : (0 : ℝ) ≤ (3 * c - 2) / 2 := by linarith
    linarith

/-- Main formula: `e(V) - e(E) ≥ 0` in the deficit model, i.e. `V ≥ E`,
for `2/3 ≤ c < 2`, `g ≥ 1`, and arbitrary naturals `b, h, x`. -/
theorem v_ge_e {c : ℝ} {g h b x : ℕ}
    (hc1 : 2 / 3 ≤ c) (hc2 : c < 2) (hg : 1 ≤ g) :
    0 ≤ 2 * (2 / 3 : ℝ) ^ x * ((2 : ℝ) ^ b - 1)
      * (c * ((2 : ℝ) ^ g - 1)
        + ((2 - c) / 2) * ((2 : ℝ) ^ g * (2 / 3 : ℝ) ^ h - 1)) := by
  have hb : (0 : ℝ) ≤ (2 : ℝ) ^ b - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ b :=
      one_le_pow₀ (by norm_num)
    linarith
  have hpre : (0 : ℝ) ≤ 2 * (2 / 3 : ℝ) ^ x * ((2 : ℝ) ^ b - 1) := by
    apply mul_nonneg _ hb
    positivity
  exact mul_nonneg hpre (bracket_nonneg hc1 hc2 hg)

/-- Boundary case `c = 2/3`: the lower bound `(3c - 2)/2` vanishes. -/
theorem boundary_c : (3 * (2 / 3 : ℝ) - 2) / 2 = 0 := by norm_num

end CollatzConjecture.VGeEFormula
