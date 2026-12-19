import Mathlib
import Collatz.Community.Ledger.DescentTree

/-! # Descent below `2^33`, part L: the classes `14587 ≤ x mod 2^16 < 15899`

Kernel runs of `DescentTree.tree` to depth `33`, gated at depth `16`. -/

namespace CollatzConjecture.DescentTwoPow33

open CollatzConjecture DescentTree

set_option maxHeartbeats 0 in
theorem block55 : tree 400 16 14587 14815 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block56 : tree 400 16 14815 15039 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block57 : tree 400 16 15039 15355 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block58 : tree 400 16 15355 15551 33 1 0 0 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem block59 : tree 400 16 15551 15899 33 1 0 0 1 = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow33
