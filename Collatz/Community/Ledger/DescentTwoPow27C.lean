import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block C (`q = 138 … 142`) -/

namespace CollatzConjecture.DescentTwoPow27


set_option maxHeartbeats 0 in
theorem blockC : okBlock [138, 139, 140, 141, 142] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
