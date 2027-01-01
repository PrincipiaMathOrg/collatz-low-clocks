import Collatz.Community.Ledger.Row314Signed69EPaidCore
import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314Shared54Floor006
import Collatz.Community.Ledger.Row314Signed69EFloor

namespace CollatzConjecture.Row314Signed69EStock
open Row314Signed69EPaidCore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

theorem registry : Book := by
  intro s
  cases s with
  | w22 => exact Row314Shared54Coupons.wallet28
  | w775 => exact Row314Shared54Coupons.wallet154
  | w11174 => exact Row314Signed69EFloor.wallet11174
  | w11175 => exact Row314Signed69EFloor.wallet11175
  | w11176 => exact Row314Signed69EFloor.wallet11176

#print axioms registry
end CollatzConjecture.Row314Signed69EStock
