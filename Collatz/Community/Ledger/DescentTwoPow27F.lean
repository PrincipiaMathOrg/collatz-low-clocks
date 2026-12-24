import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block F (`q = 153 … 157`) -/

namespace CollatzConjecture.DescentTwoPow27


set_option maxHeartbeats 0 in
theorem blockF : okBlock [153, 154, 155, 156, 157] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
