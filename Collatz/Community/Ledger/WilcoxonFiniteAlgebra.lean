import Mathlib

namespace CollatzConjecture.WilcoxonFiniteAlgebra

/-- Abstract finite algebra only; persistence is NOT established. -/
theorem wilcoxon_fh : ((1 / 4 : ℚ) / 1) = 1 / 4 ∧
    ((3 / 4 : ℚ) / (1 / 4)) = 3 ∧ (1 / 4 : ℚ) > 3 / 16 := by
  norm_num

/-- RMST step sums: A = (1, 1/2, 1/4), B = (1, 3/4, 0). -/
theorem rmst_tau : (1 : ℚ) + 1 / 2 + 1 / 4 = 7 / 4 ∧
    (1 : ℚ) + 1 / 2 = 3 / 2 ∧ (1 : ℚ) + 3 / 4 + 0 = 7 / 4 ∧
    (1 : ℚ) + 3 / 4 = 7 / 4 ∧ (3 / 2 : ℚ) - 7 / 4 = -1 / 4 ∧
    (7 / 4 : ℚ) - 7 / 4 = 0 := by
  norm_num

/-- Plateau 1/4 has multiple decompositions; identification is not forced. -/
theorem cure_plateau : (1 / 4 : ℚ) + (3 / 4) * 0 = 1 / 4 ∧
    (0 : ℚ) + 1 / 4 = 1 / 4 ∧ (1 / 8 : ℚ) + (7 / 8) * (1 / 7) = 1 / 4 := by
  norm_num

/-- AFT scale phi = 2 doubles quantiles; hazard-scale square differs. -/
theorem aft_scale (q : ℚ) : 2 * q = q + q ∧ (3 / 4 : ℚ) ^ 2 = 9 / 16 ∧
    (9 / 16 : ℚ) ≠ 1 / 2 := by
  exact ⟨by ring, by norm_num, by norm_num⟩

theorem conditional_survival : ((1 / 4 : ℚ) / (1 / 2)) = 1 / 2 ∧
    (1 / 2 : ℚ) > 1 / 4 ∧ ((1 / 4 : ℚ) / (1 / 4)) = 1 := by
  norm_num

end CollatzConjecture.WilcoxonFiniteAlgebra
