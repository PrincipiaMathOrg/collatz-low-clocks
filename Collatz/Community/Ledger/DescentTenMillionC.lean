import Mathlib
import Collatz.Community.Ledger.DescentTenMillionA

/-! # Descent up to `10^7` on the survivor classes, block C (`q = 11 … 15`)

See `DescentTenMillionA` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTenMillion

set_option maxHeartbeats 0 in
theorem blockC : okBlock [11, 12, 13, 14, 15] = true := by
  decide +kernel

end CollatzConjecture.DescentTenMillion
