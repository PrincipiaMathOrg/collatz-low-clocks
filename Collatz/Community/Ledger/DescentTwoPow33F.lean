import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part F: the classes `6911 ≤ x mod 2^16 < 8191`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block25 : tree 400 16 6911 7167 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block26 : tree 400 16 7167 7359 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block27 : tree 400 16 7359 7678 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block28 : tree 400 16 7678 7935 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block29 : tree 400 16 7935 8191 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
