import Mathlib

namespace CollatzConjecture.BetaRDependenceFiniteAlgebra

/-- Abstract finite algebra only; persistence NOT established.
Note: 17/8 is the comonotonic mean, NOT the independence mean. -/
theorem moments : ((1 / 2 + 2) / 2 : ℚ) = 5 / 4 ∧
    ((1 / 4 + 4) / 2 : ℚ) = 17 / 8 ∧
    (17 / 8 : ℚ) - (5 / 4) ^ 2 = 9 / 16 := by norm_num

theorem dependence_means : ((1 / 4 + 4) / 2 : ℚ) = 17 / 8 ∧
    (1 / 4 : ℚ) * (1 / 4) + (1 / 2) * 1 + (1 / 4) * 4 = 25 / 16 ∧
    (1 / 2 : ℚ) * 2 = 1 ∧
    (25 / 16 : ℚ) + 9 / 16 = 17 / 8 ∧ (25 / 16 : ℚ) - 9 / 16 = 1 ∧
    (25 / 16 : ℚ) + (9 / 16) * (-1 / 9) = 3 / 2 ∧
    (25 / 16 : ℚ) + (9 / 16) * (7 / 9) = 2 ∧
    (25 / 16 : ℚ) ≠ 17 / 8 := by norm_num

theorem var_product : (17 / 8 : ℚ) ^ 2 - (25 / 16) ^ 2 = 531 / 256 ∧
    (257 / 32 : ℚ) - (17 / 8) ^ 2 = 225 / 64 ∧
    (225 / 64 : ℚ) = (15 / 8) ^ 2 := by norm_num

theorem ess_hazdiff : 1 / (16 / 25 + 1 / 25 : ℚ) = 25 / 17 ∧
    1 / (4 / 9 + 1 / 9 : ℚ) = 9 / 5 ∧ 1 / (2 / 4 : ℚ) = 2 ∧
    (1 / 2 : ℚ) - 1 / 4 = 1 / 4 ∧ (1 : ℚ) / (1 / 3) = 3 ∧
    (1 / 20 : ℚ) - 1 / 40 = 1 / 40 := by norm_num

theorem frailty_cure_truncation : 1 / (1 + 1 : ℚ) = 1 / 2 ∧
    1 / (1 + 3 : ℚ) = 1 / 4 ∧ (1 / 4 : ℚ) + (3 / 4) * (1 / 2) = 5 / 8 ∧
    (1 / 8 : ℚ) / (1 / 2) = 1 / 4 ∧ (1 / 4 : ℚ) = 2 * (1 / 8) ∧
    (4 / 5 : ℚ) - 2 / 5 = 2 / 5 ∧ ((4 / 5 + 2 / 5) / 2 : ℚ) = 3 / 5 := by
  norm_num

end CollatzConjecture.BetaRDependenceFiniteAlgebra
