import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block J (`q = 109 … 113`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockJ : okBlock [109, 110, 111, 112, 113] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
