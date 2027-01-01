import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AS: the classes `56830 ≤ x mod 2^16 < 57983`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block220 : tree 400 16 56830 56991 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block221 : tree 400 16 56991 57191 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block222 : tree 400 16 57191 57455 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block223 : tree 400 16 57455 57663 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block224 : tree 400 16 57663 57983 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
