import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part U: the classes `26111 ≤ x mod 2^16 < 27227`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block100 : tree 400 16 26111 26366 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block101 : tree 400 16 26366 26623 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block102 : tree 400 16 26623 26783 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block103 : tree 400 16 26783 27035 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block104 : tree 400 16 27035 27227 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
