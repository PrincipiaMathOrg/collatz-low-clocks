import Collatz.Community.Ledger.MersenneCrossed52FactorCore

/- Crossed 52 percent Mersenne table, mod slice
   (lean-e357e8803121): residues mod 7 and mod 9 of
   total, covered, missing (exact-verified).
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52ModCore

theorem residues :
    260919263232 % 7 = 5 ∧ 135747237660 % 7 = 6 ∧
    125172025572 % 7 = 6 ∧ 260919263232 % 9 = 0 ∧
    135747237660 % 9 = 6 ∧ 125172025572 % 9 = 3 := by
  norm_num

theorem covered_sub_missing :
    135747237660 - 125172025572 = 10575212088 := by
  norm_num

theorem mod_package :
    260919263232 % 9 = 0 ∧
    135747237660 - 125172025572 = 10575212088 :=
  ⟨residues.2.2.2.1, covered_sub_missing⟩

end MersenneCrossed52ModCore
