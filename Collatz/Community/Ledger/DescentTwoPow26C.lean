import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block C (`q = 74 … 78`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockC : okBlock [74, 75, 76, 77, 78] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
