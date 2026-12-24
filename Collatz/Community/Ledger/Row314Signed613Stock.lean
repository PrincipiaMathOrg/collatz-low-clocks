import Collatz.Community.Ledger.Row314Signed613PaidCore
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Signed613Floor

namespace CollatzConjecture.Row314Signed613Stock
open Row314Signed613PaidCore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

theorem registry : Book := by
  intro s
  cases s with
  | w775 => exact Row314Shared54Coupons.wallet154
  | w11174 => exact Row314Signed613Floor.wallet11174
  | w11175 => exact Row314Signed613Floor.wallet11175

#print axioms registry
end CollatzConjecture.Row314Signed613Stock
