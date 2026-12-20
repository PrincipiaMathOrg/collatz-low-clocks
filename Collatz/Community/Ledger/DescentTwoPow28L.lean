import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block L (`q = 344 … 351`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockL : okBlock [344, 345, 346, 347, 348, 349, 350, 351] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
