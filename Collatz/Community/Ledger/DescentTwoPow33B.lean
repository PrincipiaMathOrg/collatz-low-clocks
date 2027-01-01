import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part B: the classes `1307 ≤ x mod 2^16 < 2559`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block5 : tree 400 16 1307 1511 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block6 : tree 400 16 1511 1819 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block7 : tree 400 16 1819 2046 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block8 : tree 400 16 2046 2217 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block9 : tree 400 16 2217 2559 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
