import Mathlib
import Collatz.Community.Ledger.OrbitMinimumResidueTree
import Collatz.Community.Ledger.CycleShortPeriodHundred

/-! # Descent up to `2^27` on the survivor classes, block A (`q = 128 … 132`)

Extends `DescentTwoPow26`. Starts `x = r + 2^19 q` with `r ∈ OrbitMinimumResidueTree.survivors 19`
and `128 ≤ q ≤ 255` cover the survivors in `[2^26, 2^27)`. `ok q r` checks, with fuel `420`,
that such a start falls below itself. -/

namespace CollatzConjecture.DescentTwoPow27


open CollatzConjecture CycleShortPeriodHundred

/-- The start `r + 2^19 q` descends within `420` steps. -/
def ok (q r : ℕ) : Bool :=
  descends (r + 2 ^ 19 * q) 420 (shortcutStep (r + 2 ^ 19 * q))

/-- All survivors pass for the listed `q`. -/
def okBlock (qs : List ℕ) : Bool :=
  (OrbitMinimumResidueTree.survivors 19).all fun r => qs.all fun q => ok q r

set_option maxHeartbeats 0 in
theorem blockA : okBlock [128, 129, 130, 131, 132] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow27
