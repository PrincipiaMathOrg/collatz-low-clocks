import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block I (`q = 104 … 108`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockI : okBlock [104, 105, 106, 107, 108] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
