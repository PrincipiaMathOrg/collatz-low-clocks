import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AU: the classes `59305 ≤ x mod 2^16 < 60393`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block230 : tree 400 16 59305 59561 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block231 : tree 400 16 59561 59807 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block232 : tree 400 16 59807 59995 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block233 : tree 400 16 59995 60169 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block234 : tree 400 16 60169 60393 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
