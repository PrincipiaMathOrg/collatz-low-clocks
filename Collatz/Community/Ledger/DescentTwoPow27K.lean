import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block K (`q = 178 … 182`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockK : okBlock [178, 179, 180, 181, 182] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
