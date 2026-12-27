import Collatz.Community.Ledger.MersenneCrossed52RatioCore

/- Crossed 52 percent Mersenne table, gap slice
   (lean-e357e8803121): covered exceeds missing by
   exactly 10575212088 classes, and that gap is strictly
   between 4 and 5 percent of all equal classes
   (cross-multiplied exact form; counts exact-verified).
   NOT established: certificates, Q filtering, B
   identification, cofactor paths. Collatz is not proved. -/

namespace MersenneCrossed52GapCore

/-- Covered minus missing, exact. -/
theorem covered_sub_missing :
    135747237660 - 125172025572 = 10575212088 := by
  norm_num

/-- Covered strictly exceeds missing. -/
theorem covered_gt_missing :
    125172025572 < 135747237660 := by
  norm_num

/-- Gap exceeds 4 percent, cross-multiplied. -/
theorem gap_gt_4 :
    4 * 260919263232 < 100 * 10575212088 := by
  norm_num

/-- Gap below 5 percent, cross-multiplied. -/
theorem gap_lt_5 :
    100 * 10575212088 < 5 * 260919263232 := by
  norm_num

/-- Package: exact gap and 4--5 percent bounds. -/
theorem gap_package :
    135747237660 - 125172025572 = 10575212088 ∧
    4 * 260919263232 < 100 * 10575212088 ∧
    100 * 10575212088 < 5 * 260919263232 :=
  ⟨covered_sub_missing, gap_gt_4, gap_lt_5⟩

end MersenneCrossed52GapCore
