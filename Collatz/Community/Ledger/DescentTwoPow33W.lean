import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part W: the classes `28519 ≤ x mod 2^16 < 29694`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block110 : tree 400 16 28519 28713 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block111 : tree 400 16 28713 28975 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block112 : tree 400 16 28975 29215 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block113 : tree 400 16 29215 29417 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block114 : tree 400 16 29417 29694 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
