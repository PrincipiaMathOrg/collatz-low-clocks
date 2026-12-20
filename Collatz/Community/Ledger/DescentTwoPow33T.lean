import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part T: the classes `24798 ≤ x mod 2^16 < 26111`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block95 : tree 400 16 24798 25023 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block96 : tree 400 16 25023 25257 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block97 : tree 400 16 25257 25567 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block98 : tree 400 16 25567 25919 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block99 : tree 400 16 25919 26111 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
