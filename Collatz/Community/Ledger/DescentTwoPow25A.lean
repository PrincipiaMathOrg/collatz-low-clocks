import Mathlib
import Collatz.Community.Ledger.OrbitMinimumResidueTree
import Collatz.Community.Ledger.CycleShortPeriodHundred

/-! # Descent up to `2^25` on the survivor classes, block A (`q = 32 … 36`)

Extends `DescentTwoPow24`. Starts `x = r + 2^19 q` with `r ∈ OrbitMinimumResidueTree.survivors 19`
and `32 ≤ q ≤ 63` cover the survivors in `[2^24, 2^25)`. `ok q r` checks, with fuel `320`, that
such a start falls below itself (the slowest needs `298` steps). -/

namespace CollatzConjecture.DescentTwoPow25

open CollatzConjecture CycleShortPeriodHundred

/-- The start `r + 2^19 q` descends within `320` steps. -/
def ok (q r : ℕ) : Bool :=
  descends (r + 2 ^ 19 * q) 320 (shortcutStep (r + 2 ^ 19 * q))

/-- All survivors pass for the listed `q`. -/
def okBlock (qs : List ℕ) : Bool :=
  (OrbitMinimumResidueTree.survivors 19).all fun r => qs.all fun q => ok q r

set_option maxHeartbeats 0 in
theorem blockA : okBlock [32, 33, 34, 35, 36] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow25
