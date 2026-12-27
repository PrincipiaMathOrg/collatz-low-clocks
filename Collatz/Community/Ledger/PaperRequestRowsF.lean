import Mathlib
import Collatz.Community.Ledger.PaperRequestRowsE

/- Paper-request rows, segment file F (lean-d, lean-5833f2eb395c):
segments 2-3: no ray above4.
Segment bounds 0, 2562, 5122, 7682, 10242, 12802, 15362, 17922, 18822
(initial 2 rows + 40-chunk groups of 2560). -/

namespace CollatzConjecture.PaperRequestRows

open TriplingMersenneSupport (paperRequests)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seg2 :
    ((paperRequests.drop 5122).take 2560).filter (fun r => decide (above4 r)) = [] := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seg3 :
    ((paperRequests.drop 7682).take 2560).filter (fun r => decide (above4 r)) = [] := by
  decide

end CollatzConjecture.PaperRequestRows
