import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block F (`q = 89 … 93`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockF : okBlock [89, 90, 91, 92, 93] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
