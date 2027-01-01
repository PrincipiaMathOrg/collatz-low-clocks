import Collatz.Community.Ledger.MersenneCrossed52DensityCore

/- Crossed 52 percent Mersenne table, tight-density
   slice (lean-e357e8803121), deepening
   MersenneCrossed52DensityCore: exact covered and
   missing densities pinned to four decimal places by
   cross-multiplication, and the covered fraction
   reduced by its gcd.
   NOT established: certificates, Q(c(9s)) filtering,
   B(9s) identification, cofactor paths. Collatz is
   not proved; remainder released open. -/

namespace MersenneCrossed52TightCore

/-- Covered density exceeds 5202/10000. -/
theorem covered_density_gt_5202 :
    5202 * 260919263232 < 10000 * 135747237660 := by
  norm_num

/-- Covered density is below 5203/10000. -/
theorem covered_density_lt_5203 :
    10000 * 135747237660 < 5203 * 260919263232 := by
  norm_num

/-- Missing density exceeds 4797/10000. -/
theorem missing_density_gt_4797 :
    4797 * 260919263232 < 10000 * 125172025572 := by
  norm_num

/-- Missing density is below 4798/10000. -/
theorem missing_density_lt_4798 :
    10000 * 125172025572 < 4798 * 260919263232 := by
  norm_num

/-- The covered count and the total share exactly the
    factor 12. -/
theorem covered_gcd_total :
    Nat.gcd 135747237660 260919263232 = 12 := by
  norm_num [Nat.gcd_rec]

/-- Reduced covered fraction, cross-multiplied. -/
theorem covered_reduced :
    12 * 11312269805 = 135747237660 ∧
    12 * 21743271936 = 260919263232 := by
  norm_num

/-- Covered exceeds missing by more than four percent
    of the total. -/
theorem margin_gt_four_percent :
    4 * 260919263232 < 100 * (135747237660 - 125172025572) := by
  norm_num

/-- Covered exceeds missing by less than five percent
    of the total. -/
theorem margin_lt_five_percent :
    100 * (135747237660 - 125172025572) < 5 * 260919263232 := by
  norm_num

end MersenneCrossed52TightCore
