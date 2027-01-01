import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^27`, block H (`q = 163 … 167`) -/

namespace CollatzConjecture.DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockH : okBlock [163, 164, 165, 166, 167] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
