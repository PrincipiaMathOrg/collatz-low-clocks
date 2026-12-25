import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AK: the classes `46305 ≤ x mod 2^16 < 47615`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block180 : tree 400 16 46305 46558 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block181 : tree 400 16 46558 46857 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block182 : tree 400 16 46857 47131 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block183 : tree 400 16 47131 47343 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block184 : tree 400 16 47343 47615 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
