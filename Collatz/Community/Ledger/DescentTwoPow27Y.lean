import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block Y (`q = 248 … 252`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockY : okBlock [248, 249, 250, 251, 252] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
