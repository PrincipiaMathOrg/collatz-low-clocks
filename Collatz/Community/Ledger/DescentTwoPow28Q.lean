import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block Q (`q = 384 … 391`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockQ : okBlock [384, 385, 386, 387, 388, 389, 390, 391] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
