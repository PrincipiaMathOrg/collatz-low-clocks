import Collatz.Community.Ledger.PureExitSandwich
import Collatz.Community.Ledger.EvenCoverActualParent

namespace CollatzConjecture.PureOriginalUpperClockSufficient
open Function MixedBundleTrajectory PureExitOdds EvenCoverActualParent
open PureExitSandwich (U)

/-- A sufficient odd-count condition at the actual original upper cost. -/
theorem affordable (k r : ℕ) (window : r≤11*k)
    (budget : 29*k+485*odds r (U k)+306*102≤306*r) :
    cost*shortcutStep^[r] (U k)<81000*B k 1 :=
  PureExitSandwich.sufficient k r 102 cost window budget (by decide +kernel) (by decide +kernel)

/-- Express the same condition using the odd excess over half the clock. -/
theorem fromBalance (k r : ℕ) (window : r≤11*k)
    (balance : 58*k+970*odds r (U k)+62424≤612*r) :
    cost*shortcutStep^[r] (U k)<81000*B k 1 :=
  affordable k r window (by omega)

#print axioms affordable
#print axioms fromBalance
end CollatzConjecture.PureOriginalUpperClockSufficient
