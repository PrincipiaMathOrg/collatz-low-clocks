import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part J: the classes `11983 ≤ x mod 2^16 < 13247`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block45 : tree 400 16 11983 12201 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block46 : tree 400 16 12201 12447 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block47 : tree 400 16 12447 12713 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block48 : tree 400 16 12713 12991 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block49 : tree 400 16 12991 13247 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
