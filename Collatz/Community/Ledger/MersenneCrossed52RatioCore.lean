import Collatz.Community.Ledger.MersenneCrossed52MissingCore

/- Crossed 52 percent Mersenne table, ratio-bounds slice
   (lean-e357e8803121), deepening the count/missing cores:
   covered is strictly between 52 and 53 percent of all
   equal classes (cross-multiplied exact form), and
   missing is strictly below 48 percent. NOT established:
   certificates, Q(c(9s)) filtering, B(9s)
   identification, cofactor paths, floor quotient
   identification. Collatz is not proved. -/

namespace MersenneCrossed52RatioCore

/-- Covered exceeds 52 percent, cross-multiplied. -/
theorem covered_gt_52 :
    52 * 260919263232 < 100 * 135747237660 := by
  norm_num

/-- Covered is below 53 percent, cross-multiplied. -/
theorem covered_lt_53 :
    100 * 135747237660 < 53 * 260919263232 := by
  norm_num

/-- Missing is below 48 percent, cross-multiplied. -/
theorem missing_lt_48 :
    100 * 125172025572 < 48 * 260919263232 := by
  norm_num

/-- Covered ratio in rational form. -/
theorem covered_ratio_bounds :
    (52 : ℚ) / 100 <
      135747237660 / 260919263232 ∧
    (135747237660 : ℚ) / 260919263232 < 53 / 100 := by
  constructor <;> norm_num

/-- Package: 52--53 percent covered, below 48 missing. -/
theorem ratio_package :
    52 * 260919263232 < 100 * 135747237660 ∧
    100 * 135747237660 < 53 * 260919263232 ∧
    100 * 125172025572 < 48 * 260919263232 :=
  ⟨covered_gt_52, covered_lt_53, missing_lt_48⟩

end MersenneCrossed52RatioCore
