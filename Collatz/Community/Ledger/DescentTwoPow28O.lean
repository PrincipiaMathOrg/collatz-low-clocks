import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block O (`q = 368 … 375`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockO : okBlock [368, 369, 370, 371, 372, 373, 374, 375] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
