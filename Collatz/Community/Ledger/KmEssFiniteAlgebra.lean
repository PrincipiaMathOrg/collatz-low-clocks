import Mathlib

namespace CollatzConjecture.KmEssFiniteAlgebra

/-- Abstract finite algebra only. Persistence and any Collatz instantiation
are NOT established. -/
theorem km_log_beta_r : (9 / 10 : ℚ) * (4 / 5) = 18 / 25 ∧
    (2 / 5 : ℚ) < 18 / 25 ∧ (18 / 25 : ℚ) < 4 / 5 ∧
    (1 / 10 : ℚ) + 1 / 5 = 3 / 10 ∧ (7 / 10 : ℚ) < 18 / 25 ∧
    (18 / 25 : ℚ) ≤ 10 / 13 ∧
    (1 / 90 : ℚ) + 1 / 20 = 11 / 180 ∧
    (18 / 25 : ℚ) ^ 2 * (11 / 180) = 99 / 3125 := by
  norm_num

theorem log_beta_examples : (1 / 2 : ℚ) ^ 2 = 1 / 4 ∧
    (4 + 1 / 4 : ℚ) / 2 = 17 / 8 ∧ 1 / (1 + 1 : ℚ) = 1 / 2 ∧
    1 / (1 + 1 / 9 : ℚ) = 9 / 10 := by
  norm_num

theorem ess_examples : 1 / (81 / 100 + 1 / 100 : ℚ) = 50 / 41 ∧
    1 / (9801 / 10000 + 1 / 10000 : ℚ) = 5000 / 4901 ∧
    1 / (1 / 4 + 1 / 16 + 1 / 16 : ℚ) = 8 / 3 ∧
    1 / (4 / 5 : ℚ) = 5 / 4 ∧ 1 / (1 / 9 + 4 / 9 : ℚ) = 9 / 5 := by
  norm_num

theorem hazard_odds_examples : (1 : ℚ) / (1 / 3) = 3 ∧ (2 : ℚ) < 3 ∧
    (9 / 5 : ℚ) < 9 ∧ (1 / 8 : ℚ) / (1 / 2) = 1 / 4 ∧
    (1 / 2 : ℚ) ^ 2 = 1 / 4 := by
  norm_num

theorem two_window_rmst : (1 : ℚ) + 1 / 2 + 1 / 2 = 2 ∧
    (1 : ℚ) + 1 / 2 = 3 / 2 := by
  norm_num

end CollatzConjecture.KmEssFiniteAlgebra
