import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part AN: the classes `50175 ≤ x mod 2^16 < 51527`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block195 : tree 400 16 50175 50430 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block196 : tree 400 16 50430 50729 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block197 : tree 400 16 50729 51015 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block198 : tree 400 16 51015 51263 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block199 : tree 400 16 51263 51527 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
