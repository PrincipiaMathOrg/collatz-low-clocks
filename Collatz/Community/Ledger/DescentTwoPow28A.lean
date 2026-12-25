import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A

/-! # Descent up to `2^28` on the survivor classes, block A (`q = 256 … 263`)

Extends `DescentTwoPow27` with its test `DescentTwoPow27.okBlock` (fuel `420`; the longest
descent of a survivor start in `[2^27, 2^28)` takes `395` steps). Starts `x = r + 2^19 q` with
`r ∈ OrbitMinimumResidueTree.survivors 19` and `256 ≤ q ≤ 511` cover the survivors in
`[2^27, 2^28)`. -/

namespace CollatzConjecture.DescentTwoPow28

open CollatzConjecture DescentTwoPow27

set_option maxHeartbeats 0 in
theorem blockA : okBlock [256, 257, 258, 259, 260, 261, 262, 263] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow28
