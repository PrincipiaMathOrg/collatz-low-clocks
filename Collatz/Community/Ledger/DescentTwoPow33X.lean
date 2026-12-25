import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part X: the classes `29694 ≤ x mod 2^16 < 31038`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block115 : tree 400 16 29694 29935 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block116 : tree 400 16 29935 30143 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block117 : tree 400 16 30143 30462 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block118 : tree 400 16 30462 30811 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block119 : tree 400 16 30811 31038 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
