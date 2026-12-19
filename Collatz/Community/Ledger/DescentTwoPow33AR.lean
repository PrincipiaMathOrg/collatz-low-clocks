import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AR: the classes `55463 ≤ x mod 2^16 < 56830`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block215 : tree 400 16 55463 55721 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block216 : tree 400 16 55721 56015 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block217 : tree 400 16 56015 56319 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block218 : tree 400 16 56319 56575 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block219 : tree 400 16 56575 56830 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
