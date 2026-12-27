import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part E: the classes `5503 ≤ x mod 2^16 < 6911`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block20 : tree 400 16 5503 5886 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block21 : tree 400 16 5886 6121 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block22 : tree 400 16 6121 6351 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block23 : tree 400 16 6351 6591 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block24 : tree 400 16 6591 6911 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
