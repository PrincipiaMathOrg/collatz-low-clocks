import Collatz.Community.Ledger.MersenneCrossed52SixCore

/- Crossed 52 percent Mersenne table, seven-decimal
   slice (lean-e357e8803121), deepening
   MersenneCrossed52SixCore: exact covered and
   missing densities pinned to seven decimal
   places, complementary windows.
   NOT established: certificates, Q(c(9s))
   filtering, B(9s) identification, cofactor paths.
   Collatz is not proved; remainder released open. -/

namespace MersenneCrossed52SevenCore

theorem covered_density_gt_5202652 :
    5202652 * 260919263232 < 10000000 * 135747237660 := by
  norm_num

theorem covered_density_lt_5202653 :
    10000000 * 135747237660 < 5202653 * 260919263232 := by
  norm_num

theorem missing_density_gt_4797347 :
    4797347 * 260919263232 < 10000000 * 125172025572 := by
  norm_num

theorem missing_density_lt_4797348 :
    10000000 * 125172025572 < 4797348 * 260919263232 := by
  norm_num

theorem seven_windows_complementary :
    5202652 + 4797348 = 10000000 ∧
    5202653 + 4797347 = 10000000 := by
  constructor <;> norm_num

theorem excess_count :
    135747237660 - 125172025572 = 10575212088 := by
  norm_num

theorem seven_package :
    5202652 * 260919263232 < 10000000 * 135747237660 ∧
    10000000 * 135747237660 < 5202653 * 260919263232 ∧
    4797347 * 260919263232 < 10000000 * 125172025572 ∧
    10000000 * 125172025572 < 4797348 * 260919263232 :=
  ⟨covered_density_gt_5202652, covered_density_lt_5202653,
   missing_density_gt_4797347, missing_density_lt_4797348⟩

end MersenneCrossed52SevenCore
