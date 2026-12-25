import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block R (`q = 213 … 217`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockR : okBlock [213, 214, 215, 216, 217] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
