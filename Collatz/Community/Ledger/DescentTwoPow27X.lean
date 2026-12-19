import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block X (`q = 243 … 247`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockX : okBlock [243, 244, 245, 246, 247] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
