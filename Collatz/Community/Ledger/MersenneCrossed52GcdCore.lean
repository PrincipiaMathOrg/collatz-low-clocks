import Collatz.Community.Ledger.MersenneCrossed52DigitCore

/- Crossed 52 percent Mersenne table, gcd slice
   (lean-e357e8803121): pairwise gcds equal 12
   (exact-verified). NOT established: certificates,
   Q, B, cofactor. Collatz is not proved. -/

namespace MersenneCrossed52GcdCore

theorem gcds :
    Nat.gcd 260919263232 135747237660 = 12 ∧
    Nat.gcd 135747237660 125172025572 = 12 ∧
    Nat.gcd 260919263232 125172025572 = 12 := by
  norm_num

theorem gcd_package :
    Nat.gcd 135747237660 125172025572 = 12 :=
  gcds.2.1

end MersenneCrossed52GcdCore
