import Collatz.Community.Ledger.MersenneCrossed52ResidueCore

/- Crossed 52 percent Mersenne table, share-bound
   slice (lean-e357e8803121): covered exceeds half
   total, missing below half (exact-verified).
   NOT established: certificates, Q, B, cofactor.
   Collatz is not proved. -/

namespace MersenneCrossed52ShareBoundCore

theorem share_bounds :
    260919263232 < 2 * 135747237660 ∧
    2 * 125172025572 < 260919263232 ∧
    2 * 135747237660 - 260919263232 = 10575212088 := by
  norm_num

theorem share_bound_package :
    260919263232 < 2 * 135747237660 :=
  share_bounds.1

end MersenneCrossed52ShareBoundCore
