import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part P: the classes `19695 ≤ x mod 2^16 < 20967`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block75 : tree 400 16 19695 19903 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block76 : tree 400 16 19903 20105 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block77 : tree 400 16 20105 20327 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block78 : tree 400 16 20327 20647 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block79 : tree 400 16 20647 20967 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
