import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block I (`q = 320 … 327`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockI : okBlock [320, 321, 322, 323, 324, 325, 326, 327] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
