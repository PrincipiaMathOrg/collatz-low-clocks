import Mathlib
import Collatz.Community.Ledger.DescentTwoPow24A

/-! # Descent up to `2^24` on the survivor classes, block B (`q = 24 … 28`)

See `DescentTwoPow24A` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTwoPow24

set_option maxHeartbeats 0 in
theorem blockB : okBlock [24, 25, 26, 27, 28] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow24
