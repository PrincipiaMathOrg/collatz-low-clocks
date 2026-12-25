import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block B (`q = 69 … 73`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockB : okBlock [69, 70, 71, 72, 73] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
