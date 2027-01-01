import Mathlib

/-!
# Sponsor Supports impossibility: rational core (n-4cffab7014)

Exact covered-proportion bound
`745272592072247 / 17332899271409664 < 1` (value `0.04299757...`),
so a class covered in at most that proportion cannot be fully
covered. Gate-list count and Supports identification are explicit
hypotheses. Conditional interface.
-/

namespace CollatzConjecture.SponsorSupportsImpossibility

theorem covered_proportion_lt_one :
    (745272592072247 : ℚ) / 17332899271409664 < 1 := by
  norm_num

/-- A proportion bounded by the exact fraction is not full coverage. -/
theorem not_full_coverage {p : ℚ}
    (hp : p ≤ 745272592072247 / 17332899271409664) : p < 1 :=
  lt_of_le_of_lt hp covered_proportion_lt_one

/-- Clock forms: `j = 360 + 486m` or `361 + 486m` exceed 359. -/
theorem clock_gt {m j : ℕ} (hj : j = 360 + 486 * m ∨ j = 361 + 486 * m) :
    359 < j := by
  rcases hj with h | h <;> omega

end CollatzConjecture.SponsorSupportsImpossibility
