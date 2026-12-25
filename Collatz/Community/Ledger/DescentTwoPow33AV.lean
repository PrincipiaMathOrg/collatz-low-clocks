import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AV: the classes `60393 ≤ x mod 2^16 < 61679`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block235 : tree 400 16 60393 60655 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block236 : tree 400 16 60655 60927 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block237 : tree 400 16 60927 61159 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block238 : tree 400 16 61159 61439 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block239 : tree 400 16 61439 61679 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
