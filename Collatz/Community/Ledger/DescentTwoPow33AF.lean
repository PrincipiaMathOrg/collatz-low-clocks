import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AF: the classes `40063 ≤ x mod 2^16 < 41287`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block155 : tree 400 16 40063 40319 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block156 : tree 400 16 40319 40655 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block157 : tree 400 16 40655 40863 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block158 : tree 400 16 40863 41051 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block159 : tree 400 16 41051 41287 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
