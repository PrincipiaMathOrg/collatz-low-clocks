import Mathlib
import Collatz.Community.Ledger.DescentTenMillionA

/-! # Descent up to `10^7` on the survivor classes, block B (`q = 6 … 10`)

See `DescentTenMillionA` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTenMillion

set_option maxHeartbeats 0 in
theorem blockB : okBlock [6, 7, 8, 9, 10] = true := by
  decide +kernel

end CollatzConjecture.DescentTenMillion
