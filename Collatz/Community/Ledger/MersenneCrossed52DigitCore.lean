import Collatz.Community.Ledger.MersenneCrossed52ShareBoundCore

/- Crossed 52 percent Mersenne table, digit slice
   (lean-e357e8803121): last digits mod 10/100/1000
   (exact-verified). NOT established: certificates,
   Q, B, cofactor. Collatz is not proved. -/

namespace MersenneCrossed52DigitCore

theorem digits :
    260919263232 % 1000 = 232 ∧
    135747237660 % 1000 = 660 ∧
    125172025572 % 1000 = 572 ∧
    260919263232 % 100 = 32 ∧
    135747237660 % 10 = 0 := by
  norm_num

theorem digit_package :
    135747237660 % 10 = 0 :=
  digits.2.2.2.2

end MersenneCrossed52DigitCore
