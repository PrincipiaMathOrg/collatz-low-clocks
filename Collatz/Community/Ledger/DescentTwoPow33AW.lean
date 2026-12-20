import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AW: the classes `61679 ≤ x mod 2^16 < 62823`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block240 : tree 400 16 61679 61927 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block241 : tree 400 16 61927 62143 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block242 : tree 400 16 62143 62335 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block243 : tree 400 16 62335 62601 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block244 : tree 400 16 62601 62823 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
