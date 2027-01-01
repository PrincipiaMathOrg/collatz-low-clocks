import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part O: the classes `18287 ≤ x mod 2^16 < 19695`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block70 : tree 400 16 18287 18503 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block71 : tree 400 16 18503 18847 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block72 : tree 400 16 18847 19227 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block73 : tree 400 16 19227 19455 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block74 : tree 400 16 19455 19695 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
