import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AX: the classes `62823 ≤ x mod 2^16 < 64111`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block245 : tree 400 16 62823 63017 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block246 : tree 400 16 63017 63241 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block247 : tree 400 16 63241 63647 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block248 : tree 400 16 63647 63815 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block249 : tree 400 16 63815 64111 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
