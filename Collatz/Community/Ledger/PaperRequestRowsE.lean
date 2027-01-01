import Mathlib
import Collatz.Community.Ledger.PaperRequestRowsD

/- Paper-request rows, segment file E (lean-d, lean-5833f2eb395c):
the private decode in TriplingMersenneSupport is not definitionally
equal to the local copy across modules, so the assembly filters
paperRequests directly in 2560-row segments (initial 2 rows +
40-chunk groups; bounds 0, 2562, 5122, 7682, 10242, 12802, 15362,
17922, 18822).  Segments 0-1 here: no ray above4. -/

namespace CollatzConjecture.PaperRequestRows

open TriplingMersenneSupport (paperRequests)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seg0 :
    (paperRequests.take 2562).filter (fun r => decide (above4 r)) = [] := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seg1 :
    ((paperRequests.drop 2562).take 2560).filter
      (fun r => decide (above4 r)) = [] := by
  decide

end CollatzConjecture.PaperRequestRows
