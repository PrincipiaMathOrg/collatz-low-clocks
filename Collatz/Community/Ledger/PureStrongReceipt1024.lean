import Collatz.Community.Ledger.PureStrongReceipt192

/-!
# Strong pure receipt at t = 1024 (explicit clocks)

Witnesses `m = 24104`, `n = 667` of @kelvinleung on lean-8abb5d78ed30: lower clock 261228,
upper clock 73732.
-/

namespace CollatzConjecture.PureStrongReceipt1024
open MixedLateSquare PureCurrentCylinder
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

theorem rec1024 : receipt 1024 (8 * 24104 + exponent 1024) (8 * 667 + exponent 1024) :=
  PureStrongReceipt192.receipt_of_test 1024 24104 667 (by decide +kernel)

#print axioms rec1024

end CollatzConjecture.PureStrongReceipt1024
