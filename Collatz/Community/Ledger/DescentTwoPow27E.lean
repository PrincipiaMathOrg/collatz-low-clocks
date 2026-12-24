import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block E (`q = 148 … 152`) -/

namespace CollatzConjecture.DescentTwoPow27


set_option maxHeartbeats 0 in
theorem blockE : okBlock [148, 149, 150, 151, 152] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
