import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block L (`q = 183 … 187`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockL : okBlock [183, 184, 185, 186, 187] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
