import Mathlib
import Collatz.Community.Ledger.DescentTwoPow24A

/-! # Descent up to `2^24` on the survivor classes, block C (`q = 29 … 31`)

See `DescentTwoPow24A` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTwoPow24

set_option maxHeartbeats 0 in
theorem blockC : okBlock [29, 30, 31] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow24
