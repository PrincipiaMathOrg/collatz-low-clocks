import Mathlib
import Collatz.Community.Ledger.PaperRequestRowsF

/- Halved chain after seg4 single-segment decide timed out (900s):
Paper-request rows segment 4a (lean-d, lean-5833f2eb395c):
1280-row half, no ray above4. -/

namespace CollatzConjecture.PaperRequestRows

open TriplingMersenneSupport (paperRequests)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seg4a :
    ((paperRequests.drop 10242).take 1280).filter (fun r => decide (above4 r)) = [] := by
  decide

end CollatzConjecture.PaperRequestRows
