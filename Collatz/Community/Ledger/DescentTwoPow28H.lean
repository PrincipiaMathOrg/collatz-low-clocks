import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block H (`q = 312 … 319`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockH : okBlock [312, 313, 314, 315, 316, 317, 318, 319] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
