import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part H: the classes `9307 ≤ x mod 2^16 < 10751`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block35 : tree 400 16 9307 9695 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block36 : tree 400 16 9695 9961 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block37 : tree 400 16 9961 10238 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block38 : tree 400 16 10238 10465 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block39 : tree 400 16 10465 10751 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
