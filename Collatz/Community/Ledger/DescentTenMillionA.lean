import Mathlib
import Collatz.Community.Ledger.OrbitMinimumResidueTree
import Collatz.Community.Ledger.CycleShortPeriodHundred

/-! # Descent up to `10^7` on the survivor classes, block A (`q = 1 … 5`)

Starts `x = r + 2^19 q` with `r ∈ OrbitMinimumResidueTree.survivors 19` are the only ones in
`[2^19, 10^7]` not settled by the residue tree. `ok q r` checks, with fuel `250`, that such a start
(if `≤ 10^7`) falls below itself. This block checks `q = 1, …, 5`. -/

namespace CollatzConjecture.DescentTenMillion


open CollatzConjecture CycleShortPeriodHundred

/-- The start `r + 2^19 q` is above `10^7` or descends within `250` steps. -/
def ok (q r : ℕ) : Bool :=
  decide (10000000 < r + 2 ^ 19 * q) ||
    descends (r + 2 ^ 19 * q) 250 (shortcutStep (r + 2 ^ 19 * q))

/-- All survivors pass for the listed `q`. -/
def okBlock (qs : List ℕ) : Bool :=
  (OrbitMinimumResidueTree.survivors 19).all fun r => qs.all fun q => ok q r

set_option maxHeartbeats 0 in
theorem blockA : okBlock [1, 2, 3, 4, 5] = true := by
  decide +kernel

end CollatzConjecture.DescentTenMillion
