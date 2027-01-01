import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AY: the classes `64111 ≤ x mod 2^16 < 65307`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block250 : tree 400 16 64111 64359 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block251 : tree 400 16 64359 64615 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block252 : tree 400 16 64615 64894 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block253 : tree 400 16 64894 65071 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block254 : tree 400 16 65071 65307 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
