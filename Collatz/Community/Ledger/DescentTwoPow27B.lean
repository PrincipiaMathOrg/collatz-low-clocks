import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block B (`q = 133 … 137`) -/

namespace CollatzConjecture.DescentTwoPow27


set_option maxHeartbeats 0 in
theorem blockB : okBlock [133, 134, 135, 136, 137] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
