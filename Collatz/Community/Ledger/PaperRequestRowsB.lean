import Mathlib
import Collatz.Community.Ledger.PaperRequestRowsA

/- Paper-request rows, shard file B (lean-d,
lean-5833f2eb395c): chunks 80-159 of
paperRequests, no ray with sup parent/source > 196609/4.
See PaperRequestRowsA header. -/

namespace CollatzConjecture.PaperRequestRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard2 : shardFilter 80 40 = [] := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem shard3 : shardFilter 120 40 = [] := by decide

end CollatzConjecture.PaperRequestRows
