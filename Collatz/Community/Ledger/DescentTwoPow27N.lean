import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block N (`q = 193 … 197`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockN : okBlock [193, 194, 195, 196, 197] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
