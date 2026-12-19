import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part S: the classes `23529 ≤ x mod 2^16 < 24798`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block90 : tree 400 16 23529 23806 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block91 : tree 400 16 23806 24062 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block92 : tree 400 16 24062 24271 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block93 : tree 400 16 24271 24575 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block94 : tree 400 16 24575 24798 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
