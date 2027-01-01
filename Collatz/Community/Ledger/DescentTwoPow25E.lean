import Mathlib
import Collatz.Community.Ledger.DescentTwoPow25A

/-! # Descent up to `2^25` on the survivor classes, block E (`q = 52 … 56`)

See `DescentTwoPow25A` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTwoPow25

set_option maxHeartbeats 0 in
theorem blockE : okBlock [52, 53, 54, 55, 56] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow25
