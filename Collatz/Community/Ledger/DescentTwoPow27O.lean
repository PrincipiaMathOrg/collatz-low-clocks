import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block O (`q = 198 … 202`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockO : okBlock [198, 199, 200, 201, 202] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
