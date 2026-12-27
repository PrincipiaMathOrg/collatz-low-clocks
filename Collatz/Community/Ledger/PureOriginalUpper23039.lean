import Collatz.Community.Ledger.PureOriginalUpperLater

namespace CollatzConjecture.PureOriginalUpper23039
open MixedLateSquare

set_option exponentiation.threshold 1600000
set_option maxRecDepth 250000
set_option maxHeartbeats 60000000

theorem receipt : PureOriginalUpperLater.Pays 23039 64012 :=
  PureOriginalUpperLater.certify 23039 64012 (by decide +kernel)

theorem withinTwentyThree : 64012 ≤ exponent 23039 / 23 := by decide

#print axioms receipt
#print axioms withinTwentyThree
end CollatzConjecture.PureOriginalUpper23039
