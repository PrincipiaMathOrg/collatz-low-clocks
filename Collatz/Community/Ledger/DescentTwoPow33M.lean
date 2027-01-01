import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part M: the classes `15899 ≤ x mod 2^16 < 17255`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block60 : tree 400 16 15899 16127 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block61 : tree 400 16 16127 16383 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block62 : tree 400 16 16383 16623 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block63 : tree 400 16 16623 17022 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block64 : tree 400 16 17022 17255 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
