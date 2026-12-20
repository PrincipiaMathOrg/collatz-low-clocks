import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AD: the classes `37351 ≤ x mod 2^16 < 38759`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block145 : tree 400 16 37351 37615 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block146 : tree 400 16 37615 37915 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block147 : tree 400 16 37915 38119 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block148 : tree 400 16 38119 38441 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block149 : tree 400 16 38441 38759 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
