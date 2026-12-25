import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block Z (`q = 253 … 255`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockZ : okBlock [253, 254, 255] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
