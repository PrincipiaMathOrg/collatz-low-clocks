import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block B (`q = 264 … 271`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockB : okBlock [264, 265, 266, 267, 268, 269, 270, 271] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
