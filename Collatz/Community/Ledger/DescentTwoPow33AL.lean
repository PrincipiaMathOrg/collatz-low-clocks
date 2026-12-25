import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AL: the classes `47615 ≤ x mod 2^16 < 48999`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block185 : tree 400 16 47615 47871 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block186 : tree 400 16 47871 48127 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block187 : tree 400 16 48127 48431 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block188 : tree 400 16 48431 48671 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block189 : tree 400 16 48671 48999 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
