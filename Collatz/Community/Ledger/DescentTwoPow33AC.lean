import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AC: the classes `36007 ≤ x mod 2^16 < 37351`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block140 : tree 400 16 36007 36287 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block141 : tree 400 16 36287 36606 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block142 : tree 400 16 36606 36863 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block143 : tree 400 16 36863 37115 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block144 : tree 400 16 37115 37351 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
