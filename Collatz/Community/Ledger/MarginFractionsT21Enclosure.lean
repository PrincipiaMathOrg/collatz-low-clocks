import Mathlib.Tactic

namespace MarginFractionsT21Enclosure

/-- Exact reciprocal identities for the seven margin fractions. -/
theorem margin_reciprocals :
    (1000 : ℚ) / 821 = 1 / (821 / 1000) ∧
    (100 : ℚ) / 83 = 1 / (83 / 100) ∧
    (1000 : ℚ) / 351 = 1 / (351 / 1000) ∧
    (500 : ℚ) / 131 = 1 / (131 / 500) ∧
    (800 : ℚ) / 621 = (2 / 5) / (621 / 2000) ∧
    (1000 : ℚ) / 267 = (2 / 5) / (267 / 2500) ∧
    (241 : ℚ) / 42 = 1 / (42 / 241) := by
  norm_num

/-- All seven margin fractions exceed one. -/
theorem margins_gt_one :
    (1 : ℚ) < 1000 / 821 ∧
    (1 : ℚ) < 100 / 83 ∧
    (1 : ℚ) < 1000 / 351 ∧
    (1 : ℚ) < 500 / 131 ∧
    (1 : ℚ) < 800 / 621 ∧
    (1 : ℚ) < 1000 / 267 ∧
    (1 : ℚ) < 241 / 42 := by
  norm_num

/-- Conditional enclosure: if the Ccoll sums are monotone decreasing in the
index, with the stated endpoint values at indices 20 and 22, then the
index-21 value lies between them, and its margin against `2 / 5` lies
between `800 / 621` and `1000 / 267`. -/
theorem t21_enclosure {t20 t21 t22 : ℚ}
    (hmono₁ : t22 ≤ t21) (hmono₂ : t21 ≤ t20)
    (h20 : t20 = 621 / 2000) (h22 : t22 = 267 / 2500) :
    267 / 2500 ≤ t21 ∧ t21 ≤ 621 / 2000 ∧
    800 / 621 ≤ (2 / 5) / t21 ∧ (2 / 5) / t21 ≤ 1000 / 267 := by
  subst h20
  subst h22
  have hpos : (0 : ℚ) < t21 := by linarith
  refine ⟨hmono₁, hmono₂, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith [hmono₂]
  · rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [hmono₁]

end MarginFractionsT21Enclosure
