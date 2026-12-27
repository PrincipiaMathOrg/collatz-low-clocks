import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AJ: the classes `45025 ≤ x mod 2^16 < 46305`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block175 : tree 400 16 45025 45215 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block176 : tree 400 16 45215 45543 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block177 : tree 400 16 45543 45793 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block178 : tree 400 16 45793 46107 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block179 : tree 400 16 46107 46305 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
