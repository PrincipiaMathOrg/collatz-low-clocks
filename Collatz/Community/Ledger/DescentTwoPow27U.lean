import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block U (`q = 228 … 232`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockU : okBlock [228, 229, 230, 231, 232] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
