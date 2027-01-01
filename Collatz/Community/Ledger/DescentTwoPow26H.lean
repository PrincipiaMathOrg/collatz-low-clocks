import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block H (`q = 99 … 103`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockH : okBlock [99, 100, 101, 102, 103] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
