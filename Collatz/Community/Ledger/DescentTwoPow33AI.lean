import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AI: the classes `43759 ≤ x mod 2^16 < 45025`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block170 : tree 400 16 43759 44009 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block171 : tree 400 16 44009 44263 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block172 : tree 400 16 44263 44527 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block173 : tree 400 16 44527 44751 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block174 : tree 400 16 44751 45025 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
