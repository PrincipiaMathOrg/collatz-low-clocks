import Mathlib
import Collatz.Community.Ledger.B19OccurrenceDP
import Collatz.Community.Ledger.B19OccurrenceEvalS0001

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

namespace CollatzConjecture.B19OccurrenceEval

open CollatzConjecture.B19OccurrenceDP
open CollatzConjecture.Row314CompFiveGraph (Used)
theorem shard2 : scanFrom [(143, 4262383378, 4353564672)] 500 250 =
    [(143, 4262383378, 4353564672)] := by decide
theorem shard3 : scanFrom [(143, 4262383378, 4353564672)] 750 250 =
    [(837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] := by decide
end CollatzConjecture.B19OccurrenceEval
