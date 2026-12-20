import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part Y: the classes `31038 ≤ x mod 2^16 < 32254`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block120 : tree 400 16 31038 31343 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block121 : tree 400 16 31343 31515 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block122 : tree 400 16 31515 31806 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block123 : tree 400 16 31806 31998 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block124 : tree 400 16 31998 32254 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
