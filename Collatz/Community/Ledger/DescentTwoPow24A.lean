import Mathlib
import Collatz.Community.Ledger.OrbitMinimumResidueTree
import Collatz.Community.Ledger.CycleShortPeriodHundred

/-! # Descent up to `2^24` on the survivor classes, block A (`q = 19 … 23`)

Extends `DescentTenMillion`. Starts `x = r + 2^19 q` with `r ∈ OrbitMinimumResidueTree.survivors 19`
and `19 ≤ q ≤ 31` cover the survivors in `[19·2^19, 2^24)`. `ok q r` checks, with fuel `300`, that
such a start falls below itself (the slowest needs `287` steps: `13421671`). -/

namespace CollatzConjecture.DescentTwoPow24

open CollatzConjecture CycleShortPeriodHundred

/-- The start `r + 2^19 q` descends within `300` steps. -/
def ok (q r : ℕ) : Bool :=
  descends (r + 2 ^ 19 * q) 300 (shortcutStep (r + 2 ^ 19 * q))

/-- All survivors pass for the listed `q`. -/
def okBlock (qs : List ℕ) : Bool :=
  (OrbitMinimumResidueTree.survivors 19).all fun r => qs.all fun q => ok q r

set_option maxHeartbeats 0 in
theorem blockA : okBlock [19, 20, 21, 22, 23] = true := by
  decide +kernel

end CollatzConjecture.DescentTwoPow24
