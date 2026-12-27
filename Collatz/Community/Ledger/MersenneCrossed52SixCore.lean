import Collatz.Community.Ledger.MersenneCrossed52FiveCore

/- Crossed 52 percent Mersenne table, six-decimal
   slice (lean-e357e8803121), deepening
   MersenneCrossed52FiveCore: exact covered and
   missing densities pinned to six decimal places,
   complementary and summing to the full table.
   NOT established: certificates, Q(c(9s)) filtering,
   B(9s) identification, cofactor paths. Collatz is
   not proved; remainder released open. -/

namespace MersenneCrossed52SixCore

theorem covered_density_gt_520265 :
    520265 * 260919263232 < 1000000 * 135747237660 := by
  norm_num

theorem covered_density_lt_520266 :
    1000000 * 135747237660 < 520266 * 260919263232 := by
  norm_num

theorem missing_density_gt_479734 :
    479734 * 260919263232 < 1000000 * 125172025572 := by
  norm_num

theorem missing_density_lt_479735 :
    1000000 * 125172025572 < 479735 * 260919263232 := by
  norm_num

theorem counts_sum_to_table :
    135747237660 + 125172025572 = 260919263232 := by
  norm_num

theorem six_windows_complementary :
    520265 + 479735 = 1000000 ∧
    520266 + 479734 = 1000000 := by
  constructor <;> norm_num

theorem covered_exceeds_missing :
    125172025572 < 135747237660 := by
  norm_num

theorem six_package :
    520265 * 260919263232 < 1000000 * 135747237660 ∧
    1000000 * 135747237660 < 520266 * 260919263232 ∧
    479734 * 260919263232 < 1000000 * 125172025572 ∧
    1000000 * 125172025572 < 479735 * 260919263232 :=
  ⟨covered_density_gt_520265, covered_density_lt_520266,
   missing_density_gt_479734, missing_density_lt_479735⟩

end MersenneCrossed52SixCore
