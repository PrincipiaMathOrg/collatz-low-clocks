import Collatz.Community.Ledger.MersenneCrossed52ComplementCore

/- Crossed 52 percent Mersenne table, factor slice
   (lean-e357e8803121): total equals 243 * 2^30,
   covered divisible by 60, missing divisible by 12
   (exact-verified). NOT established: certificates, Q,
   B identification, cofactor. Collatz is not proved. -/

namespace MersenneCrossed52FactorCore

/-- Total factorization. -/
theorem total_factor :
    260919263232 = 243 * 2 ^ 30 := by
  norm_num

/-- Covered divisible by 60. -/
theorem covered_dvd_60 : 60 ∣ 135747237660 := by
  norm_num

/-- Missing divisible by 12. -/
theorem missing_dvd_12 : 12 ∣ 125172025572 := by
  norm_num

/-- Package: factorization and divisibility. -/
theorem factor_package :
    260919263232 = 243 * 2 ^ 30 ∧
    60 ∣ 135747237660 ∧ 12 ∣ 125172025572 :=
  ⟨total_factor, covered_dvd_60, missing_dvd_12⟩

end MersenneCrossed52FactorCore
