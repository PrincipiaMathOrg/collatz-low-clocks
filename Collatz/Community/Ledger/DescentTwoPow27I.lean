import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block I (`q = 168 … 172`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockI : okBlock [168, 169, 170, 171, 172] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
