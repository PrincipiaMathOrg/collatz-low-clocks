import Mathlib
import Collatz.Community.Ledger.DescentTwoPow25A

/-! # Descent up to `2^25` on the survivor classes, block F (`q = 57 … 61`)

See `DescentTwoPow25A` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTwoPow25

set_option maxHeartbeats 0 in
theorem blockF : okBlock [57, 58, 59, 60, 61] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow25
