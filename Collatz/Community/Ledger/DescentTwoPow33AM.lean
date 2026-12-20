import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AM: the classes `48999 ≤ x mod 2^16 < 50175`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block190 : tree 400 16 48999 49183 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block191 : tree 400 16 49183 49377 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block192 : tree 400 16 49377 49711 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block193 : tree 400 16 49711 49919 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block194 : tree 400 16 49919 50175 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
