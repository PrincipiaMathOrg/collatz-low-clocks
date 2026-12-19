import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AT: the classes `57983 ≤ x mod 2^16 < 59305`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block225 : tree 400 16 57983 58249 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block226 : tree 400 16 58249 58505 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block227 : tree 400 16 58505 58815 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block228 : tree 400 16 58815 58971 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block229 : tree 400 16 58971 59305 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
