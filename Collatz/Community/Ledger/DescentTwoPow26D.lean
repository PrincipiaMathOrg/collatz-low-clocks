import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block D (`q = 79 … 83`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockD : okBlock [79, 80, 81, 82, 83] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
