import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block M (`q = 188 … 192`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockM : okBlock [188, 189, 190, 191, 192] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
