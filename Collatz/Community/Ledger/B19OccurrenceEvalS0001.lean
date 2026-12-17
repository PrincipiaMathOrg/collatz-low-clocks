import Mathlib
import Collatz.Community.Ledger.B19OccurrenceDP

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

namespace CollatzConjecture.B19OccurrenceEval

open CollatzConjecture.B19OccurrenceDP
open CollatzConjecture.Row314CompFiveGraph (Used)
theorem shard0 : scanFrom [] 0 250 =
    [(143, 4262383378, 4353564672)] := by decide
theorem shard1 : scanFrom [(143, 4262383378, 4353564672)] 250 250 =
    [(143, 4262383378, 4353564672)] := by decide
end CollatzConjecture.B19OccurrenceEval
