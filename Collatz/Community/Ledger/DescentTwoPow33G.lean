import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part G: the classes `8191 ≤ x mod 2^16 < 9307`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block30 : tree 400 16 8191 8359 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block31 : tree 400 16 8359 8639 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block32 : tree 400 16 8639 8935 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block33 : tree 400 16 8935 9151 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block34 : tree 400 16 9151 9307 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
