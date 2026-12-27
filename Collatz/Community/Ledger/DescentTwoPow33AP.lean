import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AP: the classes `52943 ≤ x mod 2^16 < 54270`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block205 : tree 400 16 52943 53246 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block206 : tree 400 16 53246 53470 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block207 : tree 400 16 53470 53727 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block208 : tree 400 16 53727 53967 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block209 : tree 400 16 53967 54270 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
