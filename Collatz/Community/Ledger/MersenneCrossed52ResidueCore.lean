import Collatz.Community.Ledger.MersenneCrossed52ModCore

/- Crossed 52 percent Mersenne table, residue slice
   (lean-e357e8803121): residues mod 11, 13, 17
   (exact-verified). NOT established: certificates,
   Q, B, cofactor. Collatz is not proved. -/

namespace MersenneCrossed52ResidueCore

theorem residues :
    260919263232 % 11 = 1 ∧ 135747237660 % 11 = 1 ∧
    125172025572 % 11 = 0 ∧ 260919263232 % 13 = 4 ∧
    135747237660 % 13 = 8 ∧ 125172025572 % 13 = 9 ∧
    260919263232 % 17 = 14 ∧ 135747237660 % 17 = 1 ∧
    125172025572 % 17 = 13 := by
  norm_num

theorem residue_package :
    125172025572 % 11 = 0 ∧ 260919263232 % 13 = 4 :=
  ⟨residues.2.2.1, residues.2.2.2.1⟩

end MersenneCrossed52ResidueCore
