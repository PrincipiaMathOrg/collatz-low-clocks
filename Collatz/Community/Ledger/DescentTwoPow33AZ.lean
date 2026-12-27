import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AZ: the classes `65307 ≤ x mod 2^16 < 65536`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block255 : tree 400 16 65307 65535 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block256 : tree 400 16 65535 65536 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
