import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part A: the classes `0 ≤ x mod 2^16 < 1307`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block0 : tree 400 16 0 223 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block1 : tree 400 16 223 639 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block2 : tree 400 16 639 871 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block3 : tree 400 16 871 1055 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block4 : tree 400 16 1055 1307 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
