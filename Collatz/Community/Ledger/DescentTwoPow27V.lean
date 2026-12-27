import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block V (`q = 233 … 237`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockV : okBlock [233, 234, 235, 236, 237] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
