import Mathlib
import Collatz.Community.Ledger.OrbitMinimumResidueTree
import Collatz.Community.Ledger.CycleShortPeriodHundred

/-! # Descent up to `2^26` on the survivor classes, block A (`q = 64 … 68`)

Extends `DescentTwoPow25`. Starts `x = r + 2^19 q` with `r ∈ OrbitMinimumResidueTree.survivors 19`
and `64 ≤ q ≤ 127` cover the survivors in `[2^25, 2^26)`. `ok q r` checks, with fuel `400`, that
such a start falls below itself (the slowest needs `376` steps). -/

namespace CollatzConjecture.DescentTwoPow26


open CollatzConjecture CycleShortPeriodHundred

/-- The start `r + 2^19 q` descends within `400` steps. -/
def ok (q r : ℕ) : Bool :=
  descends (r + 2 ^ 19 * q) 400 (shortcutStep (r + 2 ^ 19 * q))

/-- All survivors pass for the listed `q`. -/
def okBlock (qs : List ℕ) : Bool :=
  (OrbitMinimumResidueTree.survivors 19).all fun r => qs.all fun q => ok q r

set_option maxHeartbeats 0 in
theorem blockA : okBlock [64, 65, 66, 67, 68] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow26
