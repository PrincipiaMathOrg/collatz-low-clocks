import Mathlib.Tactic

namespace VersionCeilingsT21Interpolation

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

theorem convex_midpoint : ((621 / 2000 : ℚ) + 267 / 2500) / 2 = 4173 / 20000 := by
  norm_num

theorem alpha_nine_tenths_thresholds :
    (754 / 1000 : ℚ) / (9 / 10) = 377 / 450 ∧
    (804 / 1000 : ℚ) / (9 / 10) = 67 / 75 := by norm_num

theorem kappa_alpha_s {alpha s : ℝ} (hs : 0 < s)
    (h : alpha * s ≤ 754 / 1000) : alpha ≤ (754 / 1000) / s := by
  rw [le_div_iff₀ hs]
  linarith [h]

/-- Ratio-law interpolation: a positive geometric mean of the endpoint
values lies in the stated interval. -/
theorem ratio_law_interval {t21 : ℚ} (hpos : 0 < t21)
    (h : t21 ^ 2 = (621 / 2000) * (267 / 2500)) :
    621 / 4000 ≤ t21 ∧ t21 ≤ 267 / 1250 := by
  constructor
  · by_contra hlt
    push Not at hlt
    have hprod : (0 : ℚ) < (621 / 4000 - t21) * (621 / 4000 + t21) :=
      mul_pos (sub_pos.mpr hlt) (by linarith)
    nlinarith [h, hprod]
  · by_contra hgt
    push Not at hgt
    have hprod : (0 : ℚ) < (t21 - 267 / 1250) * (t21 + 267 / 1250) :=
      mul_pos (sub_pos.mpr hgt) (by linarith)
    nlinarith [h, hprod]

end VersionCeilingsT21Interpolation
