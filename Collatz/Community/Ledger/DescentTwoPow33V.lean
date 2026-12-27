import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part V: the classes `27227 ≤ x mod 2^16 < 28519`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block105 : tree 400 16 27227 27454 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block106 : tree 400 16 27454 27751 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block107 : tree 400 16 27751 27967 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block108 : tree 400 16 27967 28315 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block109 : tree 400 16 28315 28519 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
