import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26A

/-! # Descent up to `2^26`, block L (`q = 119 … 123`) -/

namespace CollatzConjecture.DescentTwoPow26


set_option maxHeartbeats 0 in
theorem blockL : okBlock [119, 120, 121, 122, 123] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
