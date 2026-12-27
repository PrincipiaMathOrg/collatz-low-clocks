import Mathlib.Tactic

namespace AlphaRepairArithmetic

theorem alpha_le_of_sup_ge {alpha supK : ℝ} (hsup : 83 / 100 ≤ supK)
    (h : alpha * supK ≤ 804 / 1000) : alpha ≤ 402 / 415 := by
  by_contra hgt
  push Not at hgt
  have hpos : (0 : ℝ) < supK := by linarith
  have h1 : (402 / 415 : ℝ) * supK < alpha * supK :=
    mul_lt_mul_of_pos_right hgt hpos
  have h2 : (804 : ℝ) / 1000 ≤ (402 / 415) * supK := by nlinarith
  linarith

theorem alpha_le_of_sup_ge' {alpha supK : ℝ} (hsup : 83 / 100 ≤ supK)
    (h : alpha * supK ≤ 754 / 1000) : alpha ≤ 377 / 415 := by
  by_contra hgt
  push Not at hgt
  have hpos : (0 : ℝ) < supK := by linarith
  have h1 : (377 / 415 : ℝ) * supK < alpha * supK :=
    mul_lt_mul_of_pos_right hgt hpos
  have h2 : (754 : ℝ) / 1000 ≤ (377 / 415) * supK := by nlinarith
  linarith

theorem deficits {supK : ℝ} (hsup : 83 / 100 ≤ supK) :
    13 / 500 ≤ supK - 804 / 1000 ∧ 19 / 250 ≤ supK - 754 / 1000 := by
  constructor <;> linarith

theorem margin_ratio : (374 : ℝ) / 100 / (129 / 100) = 374 / 129 := by
  norm_num

end AlphaRepairArithmetic
