import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block T (`q = 223 … 227`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockT : okBlock [223, 224, 225, 226, 227] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
