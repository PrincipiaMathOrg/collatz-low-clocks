import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AQ: the classes `54270 ≤ x mod 2^16 < 55463`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block210 : tree 400 16 54270 54511 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block211 : tree 400 16 54511 54761 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block212 : tree 400 16 54761 55039 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block213 : tree 400 16 55039 55294 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block214 : tree 400 16 55294 55463 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
