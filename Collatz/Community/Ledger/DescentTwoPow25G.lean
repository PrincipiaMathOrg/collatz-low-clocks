import Mathlib
import Collatz.Community.Ledger.DescentTwoPow25A

/-! # Descent up to `2^25` on the survivor classes, block G (`q = 62 … 63`)

See `DescentTwoPow25A` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTwoPow25

set_option maxHeartbeats 0 in
theorem blockG : okBlock [62, 63] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow25
