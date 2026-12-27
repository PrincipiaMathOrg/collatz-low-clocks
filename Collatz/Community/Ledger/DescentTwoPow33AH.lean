import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AH: the classes `42655 ≤ x mod 2^16 < 43759`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block165 : tree 400 16 42655 42879 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block166 : tree 400 16 42879 43135 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block167 : tree 400 16 43135 43263 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block168 : tree 400 16 43263 43519 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block169 : tree 400 16 43519 43759 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
