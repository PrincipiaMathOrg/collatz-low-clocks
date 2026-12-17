import Mathlib
import Collatz.Community.Ledger.PaperRequestRowsB

/- Paper-request rows, shard file C (lean-d,
lean-5833f2eb395c): chunks 160-239 of
paperRequests, no ray with sup parent/source > 196609/4.
See PaperRequestRowsA header. -/

namespace CollatzConjecture.PaperRequestRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard4 : shardFilter 160 40 = [] := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard5 : shardFilter 200 40 = [] := by decide

end CollatzConjecture.PaperRequestRows
