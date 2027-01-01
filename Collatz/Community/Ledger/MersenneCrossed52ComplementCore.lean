import Collatz.Community.Ledger.MersenneCrossed52ShareCore

/- Crossed 52 percent Mersenne table, complement slice
   (lean-e357e8803121): missing is total minus covered,
   covered is total minus missing, missing share above
   47 percent cross-multiplied. NOT established:
   certificates, Q, B identification, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52ComplementCore

/-- Missing equals total minus covered. -/
theorem missing_eq_total_sub :
    125172025572 = 260919263232 - 135747237660 := by
  norm_num

/-- Covered equals total minus missing. -/
theorem covered_eq_total_sub :
    135747237660 = 260919263232 - 125172025572 := by
  norm_num

/-- Missing above 47 percent, cross-multiplied. -/
theorem missing_gt_47 :
    47 * 260919263232 < 100 * 125172025572 := by
  norm_num

/-- Package: complement identities and bound. -/
theorem complement_package :
    125172025572 = 260919263232 - 135747237660 ∧
    47 * 260919263232 < 100 * 125172025572 :=
  ⟨missing_eq_total_sub, missing_gt_47⟩

end MersenneCrossed52ComplementCore
