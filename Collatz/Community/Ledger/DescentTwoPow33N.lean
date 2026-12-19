import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part N: the classes `17255 ≤ x mod 2^16 < 18287`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block65 : tree 400 16 17255 17407 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block66 : tree 400 16 17407 17647 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block67 : tree 400 16 17647 17871 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block68 : tree 400 16 17871 18075 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block69 : tree 400 16 18075 18287 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
