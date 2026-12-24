import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AB: the classes `34811 ≤ x mod 2^16 < 36007`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block135 : tree 400 16 34811 34975 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block136 : tree 400 16 34975 35294 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block137 : tree 400 16 35294 35593 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block138 : tree 400 16 35593 35823 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block139 : tree 400 16 35823 36007 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
