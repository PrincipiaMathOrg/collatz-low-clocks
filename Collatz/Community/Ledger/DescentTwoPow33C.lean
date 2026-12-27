import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part C: the classes `2559 ≤ x mod 2^16 < 4065`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block10 : tree 400 16 2559 2942 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block11 : tree 400 16 2942 3175 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block12 : tree 400 16 3175 3391 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block13 : tree 400 16 3391 3775 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block14 : tree 400 16 3775 4065 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
