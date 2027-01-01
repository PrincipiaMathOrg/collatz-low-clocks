import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block M (`q = 352 … 359`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockM : okBlock [352, 353, 354, 355, 356, 357, 358, 359] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
