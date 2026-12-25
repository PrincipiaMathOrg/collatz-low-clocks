import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AO: the classes `51527 ≤ x mod 2^16 < 52943`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block200 : tree 400 16 51527 51839 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block201 : tree 400 16 51839 52095 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block202 : tree 400 16 52095 52379 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block203 : tree 400 16 52379 52639 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block204 : tree 400 16 52639 52943 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
