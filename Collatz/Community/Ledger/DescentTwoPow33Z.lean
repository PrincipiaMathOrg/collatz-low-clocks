import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part Z: the classes `32254 ≤ x mod 2^16 < 33471`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block125 : tree 400 16 32254 32495 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block126 : tree 400 16 32495 32766 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block127 : tree 400 16 32766 32879 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block128 : tree 400 16 32879 33193 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block129 : tree 400 16 33193 33471 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
