import Mathlib
import Collatz.Community.Ledger.DescentTwoPow28A

/-! # Descent up to `2^28`, block N (`q = 360 … 367`) -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockN : okBlock [360, 361, 362, 363, 364, 365, 366, 367] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
