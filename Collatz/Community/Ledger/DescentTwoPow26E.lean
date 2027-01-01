import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block E (`q = 84 … 88`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockE : okBlock [84, 85, 86, 87, 88] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
