import Collatz.Community.Ledger.PureStrongReceipt192

/-!
# Strong pure receipt at t = 511 (explicit clocks)

Witnesses `m = 12444`, `n = 481` of @kelvinleung on lean-8abb5d78ed30: lower clock 134090,
upper clock 38386.
-/

namespace CollatzConjecture.PureStrongReceipt511
open MixedLateSquare PureCurrentCylinder
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

theorem rec511 : receipt 511 (8 * 12444 + exponent 511) (8 * 481 + exponent 511) :=
  PureStrongReceipt192.receipt_of_test 511 12444 481 (by decide +kernel)

#print axioms rec511

end CollatzConjecture.PureStrongReceipt511
