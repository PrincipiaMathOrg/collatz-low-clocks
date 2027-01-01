import Collatz.Community.Ledger.MersenneCrossed52TotalCore

/- Crossed 52 percent Mersenne table, share slice
   (lean-e357e8803121): covered share strictly between
   13/25 and 53/100, missing share below 12/25, rational
   exact form. NOT established: certificates, Q
   filtering, B identification, cofactor paths.
   Collatz is not proved. -/

namespace MersenneCrossed52ShareCore

/-- Covered share bounds, rational form. -/
theorem covered_share_bounds :
    (13 : ℚ) / 25 <
      135747237660 / 260919263232 ∧
    (135747237660 : ℚ) / 260919263232 < 53 / 100 := by
  constructor <;> norm_num

/-- Missing share below 12/25, rational form. -/
theorem missing_share_lt :
    (125172025572 : ℚ) / 260919263232 < 12 / 25 := by
  norm_num

/-- Shares sum to one. -/
theorem shares_sum_one :
    (135747237660 : ℚ) / 260919263232 +
      125172025572 / 260919263232 = 1 := by
  norm_num

/-- Package: share bounds and sum. -/
theorem share_package :
    (13 : ℚ) / 25 <
      135747237660 / 260919263232 ∧
    (125172025572 : ℚ) / 260919263232 < 12 / 25 :=
  ⟨covered_share_bounds.1, missing_share_lt⟩

end MersenneCrossed52ShareCore
