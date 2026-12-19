import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AA: the classes `33471 ≤ x mod 2^16 < 34811`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block130 : tree 400 16 33471 33758 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block131 : tree 400 16 33758 34023 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block132 : tree 400 16 34023 34207 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block133 : tree 400 16 34207 34511 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block134 : tree 400 16 34511 34811 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
