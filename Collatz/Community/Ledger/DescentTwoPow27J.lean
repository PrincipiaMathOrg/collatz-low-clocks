import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block J (`q = 173 … 177`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockJ : okBlock [173, 174, 175, 176, 177] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
