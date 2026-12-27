import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block R (`q = 392 … 399`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockR : okBlock [392, 393, 394, 395, 396, 397, 398, 399] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
