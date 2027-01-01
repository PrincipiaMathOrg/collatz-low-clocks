import Mathlib

namespace CollatzConjecture.SchoenfeldFiniteAlgebra

/-- Abstract finite algebra only; persistence is NOT established.
`E p L = 1 / (p * (1-p) * L^2)`. -/
def E (p L : ℚ) : ℚ := 1 / (p * (1 - p) * L ^ 2)

theorem schoenfeld_events : E (1 / 2) 1 = 4 ∧ E (1 / 4) 1 = 16 / 3 ∧
    E (1 / 4) 1 / E (1 / 2) 1 = 4 / 3 ∧ E (1 / 2) 2 = 1 ∧
    E (1 / 2) (1 / 2) = 16 := by
  norm_num [E]

/-- Centred sums for t = 0,1,2,3 (mean 3/2). -/
theorem trend_sums :
    ((-3 : ℚ) + (-1) + 1 + 3) / 4 = 0 ∧
    (0 - 3 / 2 : ℚ) * (-3) + (1 - 3 / 2) * (-1) +
      (2 - 3 / 2) * 1 + (3 - 3 / 2) * 3 = 10 ∧
    (0 - 3 / 2 : ℚ) ^ 2 + (1 - 3 / 2) ^ 2 +
      (2 - 3 / 2) ^ 2 + (3 - 3 / 2) ^ 2 = 5 ∧
    (10 : ℚ) / 5 = 2 ∧
    ((1 : ℚ) + (-1) + (-1) + 1) / 4 = 0 ∧
    (0 - 3 / 2 : ℚ) * 1 + (1 - 3 / 2) * (-1) +
      (2 - 3 / 2) * (-1) + (3 - 3 / 2) * 1 = 0 := by
  norm_num

theorem uno_ess : (3 / 4 : ℚ) < 7 / 8 ∧ (5 / 4 : ℚ) ^ 2 = 25 / 16 ∧
    (2 : ℚ) ^ 2 = 4 ∧ 1 / (16 / 25 + 1 / 25 : ℚ) = 25 / 17 := by
  norm_num

/-- ICI / signed cancellation / merged-bin values as stated. -/
theorem ici_values : ((0 : ℚ) + 1 / 4 + 1 / 2) / 3 = 1 / 4 ∧
    ((1 / 4 : ℚ) + (-1 / 4)) = 0 ∧ (0 : ℚ) ≠ 1 / 4 ∧
    (1 / 2 : ℚ) = 1 / 2 ∧ (1 / 4 : ℚ) < 1 / 2 := by
  norm_num

/-- Decision-curve net benefit at the stated thresholds, incl. the flip. -/
theorem decision_curve : (2 / 10 : ℚ) - (1 / 10) * (1 / 3) = 1 / 6 ∧
    (1 / 5 : ℚ) - (4 / 5) * (1 / 3) = -1 / 15 ∧
    (3 / 10 : ℚ) > 2 / 10 ∧ (1 / 10 : ℚ) < 2 / 10 := by
  norm_num

end CollatzConjecture.SchoenfeldFiniteAlgebra
