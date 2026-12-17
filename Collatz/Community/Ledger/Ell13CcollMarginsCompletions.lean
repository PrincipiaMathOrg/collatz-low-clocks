import Mathlib.Tactic

namespace Ell13CcollMarginsCompletions

theorem exact_margins :
    (1 : ℚ) / (735 / 1000) = 200 / 147 ∧
    (4 / 10 : ℚ) / (1068 / 10000) = 1000 / 267 ∧
    (4 / 10 : ℚ) / (1358 / 100000) = 20000 / 679 ∧
    (1 : ℚ) / (262 / 1000) = 500 / 131 ∧
    (1155 / 1000 : ℚ) - 83 / 100 = 13 / 40 := by
  norm_num

/-- Abstract two-completions statement: the ratio verdict at threshold
`754 / 1000` differs between the completions `(83/100, 20/100)` and
`(50/100, 39/100)`. -/
theorem two_completions_opposite_verdicts :
    (20 / 100 : ℚ) / (83 / 100) ≤ 754 / 1000 ∧
    ¬ ((39 / 100 : ℚ) / (50 / 100) ≤ 754 / 1000) := by
  norm_num

theorem two_completions_ratios :
    (20 / 100 : ℚ) / (83 / 100) = 20 / 83 ∧
    (39 / 100 : ℚ) / (50 / 100) = 39 / 50 := by
  norm_num

end Ell13CcollMarginsCompletions
