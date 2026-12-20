import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part Q: the classes `20967 ≤ x mod 2^16 < 22143`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block80 : tree 400 16 20967 21161 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block81 : tree 400 16 21161 21439 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block82 : tree 400 16 21439 21641 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block83 : tree 400 16 21641 21887 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block84 : tree 400 16 21887 22143 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
