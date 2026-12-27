import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block E (`q = 288 … 295`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockE : okBlock [288, 289, 290, 291, 292, 293, 294, 295] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
