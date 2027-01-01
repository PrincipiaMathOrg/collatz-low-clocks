import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part D: the classes `4065 ≤ x mod 2^16 < 5503`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block15 : tree 400 16 4065 4263 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block16 : tree 400 16 4263 4583 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block17 : tree 400 16 4583 4841 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block18 : tree 400 16 4841 5211 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block19 : tree 400 16 5211 5503 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
