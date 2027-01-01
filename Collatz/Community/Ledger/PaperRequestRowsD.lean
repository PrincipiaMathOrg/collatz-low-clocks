import Mathlib
import Collatz.Community.Ledger.PaperRequestRowsC

/- Paper-request rows, shard file D (lean-d,
lean-5833f2eb395c): chunks 240-279 of
paperRequests, no ray with sup parent/source > 196609/4.
See PaperRequestRowsA header. -/

namespace CollatzConjecture.PaperRequestRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard6 : shardFilter 240 40 = [] := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard7 : shardFilter 280 15 = rows30 := by decide

end CollatzConjecture.PaperRequestRows
