import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block D (`q = 280 … 287`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockD : okBlock [280, 281, 282, 283, 284, 285, 286, 287] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
