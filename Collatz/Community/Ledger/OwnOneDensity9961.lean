import Collatz.Community.Ledger.OwnOneDensity9961Core
import Collatz.Community.Ledger.Row314OwnOneParentIff

/-!
# OwnOne parent finite count 9961/20000 (tcejvan19 n-0bb5adf477)

Bridge from the standalone residue count to the landed OwnOne
characterization.  Scope: finite density count only; no Guarded tile
closed, neither callback discharged, Collatz not proved.
-/

namespace CollatzConjecture.OwnOneDensity9961

open OwnOneDensity9961Core (ownOneIndex count_lt_20000)
open Row314OwnOneParentIff (ownOne_parent_iff)

/-- Exactly 9961 parent indices `h < 20000` satisfy
`OwnOne (parent h)`. -/
theorem count_ownOne_parent_lt_20000 :
    ((List.range 20000).filter
      (fun h => decide (Row314OwnTwoLift.OwnOne
        (Row314CommonRank.parent h)))).length = 9961 := by
  have hfilter :
      (List.range 20000).filter
          (fun h => decide (Row314OwnTwoLift.OwnOne
            (Row314CommonRank.parent h)))
        = (List.range 20000).filter
          (fun h => decide (ownOneIndex h)) := by
    apply List.filter_congr
    intro h _
    exact decide_eq_decide.mpr (ownOne_parent_iff h)
  rw [hfilter]
  exact count_lt_20000

end CollatzConjecture.OwnOneDensity9961
