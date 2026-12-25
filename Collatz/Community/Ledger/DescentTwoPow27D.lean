import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block D (`q = 143 … 147`) -/

namespace CollatzConjecture.DescentTwoPow27


set_option maxHeartbeats 0 in
theorem blockD : okBlock [143, 144, 145, 146, 147] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
