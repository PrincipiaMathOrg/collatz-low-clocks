import Collatz.Community.Ledger.MersenneCrossed52GapCore

/- Crossed 52 percent Mersenne table, total slice
   (lean-e357e8803121): covered plus missing equals the
   total equal-class count, covered is more than half
   the total, missing less than half (exact-verified).
   NOT established: certificates, Q filtering, B
   identification, cofactor paths. Collatz not proved. -/

namespace MersenneCrossed52TotalCore

/-- Covered plus missing equals total. -/
theorem covered_add_missing :
    135747237660 + 125172025572 = 260919263232 := by
  norm_num

/-- Covered exceeds half the total, doubled form. -/
theorem covered_gt_half :
    260919263232 < 2 * 135747237660 := by
  norm_num

/-- Missing below half the total, doubled form. -/
theorem missing_lt_half :
    2 * 125172025572 < 260919263232 := by
  norm_num

/-- Package: total decomposition and half bounds. -/
theorem total_package :
    135747237660 + 125172025572 = 260919263232 ∧
    260919263232 < 2 * 135747237660 ∧
    2 * 125172025572 < 260919263232 :=
  ⟨covered_add_missing, covered_gt_half, missing_lt_half⟩

end MersenneCrossed52TotalCore
