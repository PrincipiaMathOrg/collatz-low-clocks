import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part R: the classes `22143 ≤ x mod 2^16 < 23529`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block85 : tree 400 16 22143 22439 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block86 : tree 400 16 22439 22697 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block87 : tree 400 16 22697 22855 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block88 : tree 400 16 22855 23209 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block89 : tree 400 16 23209 23529 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
