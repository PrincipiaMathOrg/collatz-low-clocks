import Mathlib.Tactic

namespace JointPinningCeilingsT21Laws

theorem alpha_ceilings_754 :
    (754 / 1000 : ℚ) / (262 / 1000) = 377 / 131 ∧
    (754 / 1000 : ℚ) / (351 / 1000) = 754 / 351 ∧
    (754 / 1000 : ℚ) / (705 / 1000) = 754 / 705 ∧
    (754 / 1000 : ℚ) / (821 / 1000) = 754 / 821 ∧
    (754 / 1000 : ℚ) / (83 / 100) = 377 / 415 ∧
    (754 / 1000 : ℚ) / (1155 / 1000) = 754 / 1155 ∧
    (754 / 1000 : ℚ) / (1352 / 1000) = 377 / 676 ∧
    (754 / 1000 : ℚ) / (252 / 100) = 377 / 1260 := by norm_num

theorem alpha_ceilings_804 :
    (804 / 1000 : ℚ) / (262 / 1000) = 402 / 131 ∧
    (804 / 1000 : ℚ) / (351 / 1000) = 268 / 117 ∧
    (804 / 1000 : ℚ) / (705 / 1000) = 268 / 235 ∧
    (804 / 1000 : ℚ) / (821 / 1000) = 804 / 821 ∧
    (804 / 1000 : ℚ) / (83 / 100) = 402 / 415 ∧
    (804 / 1000 : ℚ) / (1155 / 1000) = 268 / 385 ∧
    (804 / 1000 : ℚ) / (1352 / 1000) = 201 / 338 ∧
    (804 / 1000 : ℚ) / (252 / 100) = 67 / 210 := by norm_num

theorem automatic_verdict {alpha s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 754 / 1000) (ha : alpha ≤ 1) : alpha * s ≤ 754 / 1000 := by
  nlinarith [mul_le_mul_of_nonneg_right ha hs0]

theorem t21_midpoint : ((621 / 2000 : ℚ) + 267 / 2500) / 2 = 4173 / 20000 := by
  norm_num

theorem t21_convex_margin {t21 : ℚ} (hpos : 0 < t21)
    (hconv : t21 ≤ 4173 / 20000) : 8000 / 4173 ≤ (2 / 5) / t21 := by
  rw [div_le_div_iff₀ (by norm_num) hpos]
  nlinarith

theorem t21_concave_margin {t21 : ℚ} (hpos : 0 < t21)
    (hconc : 4173 / 20000 ≤ t21) : (2 / 5) / t21 ≤ 8000 / 4173 := by
  rw [div_le_div_iff₀ hpos (by norm_num)]
  nlinarith

theorem t21_ratio_sq : (621 / 2000 : ℚ) * (267 / 2500) = 165807 / 5000000 := by
  norm_num

end JointPinningCeilingsT21Laws
