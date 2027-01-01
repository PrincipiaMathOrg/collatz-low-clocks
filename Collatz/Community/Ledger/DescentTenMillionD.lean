import Mathlib
import Collatz.Community.Ledger.DescentTenMillionA

/-! # Descent up to `10^7` on the survivor classes, block D (`q = 16 … 19`)

See `DescentTenMillionA` for `ok` and `okBlock`. -/

namespace CollatzConjecture.DescentTenMillion

set_option maxHeartbeats 0 in
theorem blockD : okBlock [16, 17, 18, 19] = true := by
  decide +kernel

end CollatzConjecture.DescentTenMillion
