import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block K (`q = 336 … 343`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockK : okBlock [336, 337, 338, 339, 340, 341, 342, 343] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
