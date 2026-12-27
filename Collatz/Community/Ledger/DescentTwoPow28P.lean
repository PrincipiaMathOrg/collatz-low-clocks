import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block P (`q = 376 … 383`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockP : okBlock [376, 377, 378, 379, 380, 381, 382, 383] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
