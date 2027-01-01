import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part I: the classes `10751 ≤ x mod 2^16 < 11983`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block40 : tree 400 16 10751 10983 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block41 : tree 400 16 10983 11175 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block42 : tree 400 16 11175 11471 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block43 : tree 400 16 11471 11623 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block44 : tree 400 16 11623 11983 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
