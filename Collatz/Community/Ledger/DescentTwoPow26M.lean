import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block M (`q = 124 … 127`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockM : okBlock [124, 125, 126, 127] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
