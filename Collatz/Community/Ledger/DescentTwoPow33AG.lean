import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AG: the classes `41287 ≤ x mod 2^16 < 42655`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block160 : tree 400 16 41287 41641 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block161 : tree 400 16 41641 41919 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block162 : tree 400 16 41919 42111 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block163 : tree 400 16 42111 42462 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block164 : tree 400 16 42462 42655 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
