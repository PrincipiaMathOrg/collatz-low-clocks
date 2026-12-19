import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block G (`q = 158 … 162`) -/

namespace CollatzConjecture.DescentTwoPow27


set_option maxHeartbeats 0 in
theorem blockG : okBlock [158, 159, 160, 161, 162] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
