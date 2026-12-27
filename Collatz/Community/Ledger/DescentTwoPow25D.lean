import Mathlib
import Collatz.Community.Ledger.DescentTwoPow25A

/-! # Descent up to `2^25` on the survivor classes, block D (`q = 47 … 51`)

See `DescentTwoPow25A` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTwoPow25

set_option maxHeartbeats 0 in
theorem blockD : okBlock [47, 48, 49, 50, 51] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow25
