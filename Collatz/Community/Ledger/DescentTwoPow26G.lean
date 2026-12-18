import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block G (`q = 94 … 98`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockG : okBlock [94, 95, 96, 97, 98] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
