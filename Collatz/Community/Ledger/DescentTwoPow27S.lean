import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block S (`q = 218 … 222`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockS : okBlock [218, 219, 220, 221, 222] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
