import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block J (`q = 328 … 335`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockJ : okBlock [328, 329, 330, 331, 332, 333, 334, 335] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
