import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block F (`q = 296 … 303`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockF : okBlock [296, 297, 298, 299, 300, 301, 302, 303] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
