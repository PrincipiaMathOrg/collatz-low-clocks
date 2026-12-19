import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part K: the classes `13247 ≤ x mod 2^16 < 14587`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block50 : tree 400 16 13247 13481 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block51 : tree 400 16 13481 13801 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block52 : tree 400 16 13801 14107 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block53 : tree 400 16 14107 14427 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block54 : tree 400 16 14427 14587 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
