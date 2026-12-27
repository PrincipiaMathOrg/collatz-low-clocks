import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block G (`q = 304 … 311`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockG : okBlock [304, 305, 306, 307, 308, 309, 310, 311] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
