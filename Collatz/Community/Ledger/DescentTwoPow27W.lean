import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block W (`q = 238 … 242`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockW : okBlock [238, 239, 240, 241, 242] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
