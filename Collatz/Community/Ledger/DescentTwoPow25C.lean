import Mathlib
import Collatz.Community.Ledger.DescentTwoPow25A

/-! # Descent up to `2^25` on the survivor classes, block C (`q = 42 … 46`)

See `DescentTwoPow25A` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTwoPow25

set_option maxHeartbeats 0 in
theorem blockC : okBlock [42, 43, 44, 45, 46] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow25
