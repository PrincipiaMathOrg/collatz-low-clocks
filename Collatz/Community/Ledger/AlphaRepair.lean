import Mathlib.Tactic

namespace AlphaRepair

theorem alpha_le_804 (alpha supK : ℚ) (hsup : 83 / 100 ≤ supK)
    (h : alpha * supK ≤ 804 / 1000) (ha : 0 ≤ alpha) :
    alpha ≤ 402 / 415 := by
  nlinarith [h, hsup, ha, mul_le_mul_of_nonneg_left hsup ha]

theorem alpha_le_754 (alpha supK : ℚ) (hsup : 83 / 100 ≤ supK)
    (h : alpha * supK ≤ 754 / 1000) (ha : 0 ≤ alpha) :
    alpha ≤ 377 / 415 := by
  nlinarith [h, hsup, ha, mul_le_mul_of_nonneg_left hsup ha]

theorem deficits (supK : ℚ) (hsup : 83 / 100 ≤ supK) :
    13 / 500 ≤ supK - 804 / 1000 ∧ 19 / 250 ≤ supK - 754 / 1000 := by
  constructor <;> linarith

theorem margin_ratio : (374 : ℚ) / 100 / (129 / 100) = 374 / 129 := by norm_num

end AlphaRepair
