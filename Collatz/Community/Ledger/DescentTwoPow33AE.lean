import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AE: the classes `38759 ≤ x mod 2^16 < 40063`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block150 : tree 400 16 38759 39071 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block151 : tree 400 16 39071 39231 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block152 : tree 400 16 39231 39593 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block153 : tree 400 16 39593 39871 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block154 : tree 400 16 39871 40063 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
