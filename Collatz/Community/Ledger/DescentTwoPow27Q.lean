import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block Q (`q = 208 … 212`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockQ : okBlock [208, 209, 210, 211, 212] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
