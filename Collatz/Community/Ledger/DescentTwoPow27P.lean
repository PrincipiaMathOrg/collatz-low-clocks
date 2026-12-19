import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block P (`q = 203 … 207`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockP : okBlock [203, 204, 205, 206, 207] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
