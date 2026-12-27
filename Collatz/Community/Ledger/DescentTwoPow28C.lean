import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block C (`q = 272 … 279`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockC : okBlock [272, 273, 274, 275, 276, 277, 278, 279] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
