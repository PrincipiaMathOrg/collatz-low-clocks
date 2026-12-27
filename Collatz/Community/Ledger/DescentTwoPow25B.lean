import Mathlib
import Collatz.Community.Ledger.DescentTwoPow25A

/-! # Descent up to `2^25` on the survivor classes, block B (`q = 37 … 41`)

See `DescentTwoPow25A` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTwoPow25


set_option maxHeartbeats 0 in
theorem blockB : okBlock [37, 38, 39, 40, 41] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow25
