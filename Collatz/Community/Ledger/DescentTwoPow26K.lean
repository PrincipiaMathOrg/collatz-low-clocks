import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block K (`q = 114 … 118`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockK : okBlock [114, 115, 116, 117, 118] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
