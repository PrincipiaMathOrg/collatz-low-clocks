import Mathlib
import Collatz.Community.Ledger.B19OccurrenceDP
import Collatz.Community.Ledger.B19OccurrenceEvalS0405

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

namespace CollatzConjecture.B19OccurrenceEval

open CollatzConjecture.B19OccurrenceDP
open CollatzConjecture.Row314CompFiveGraph (Used)
theorem shard6 : scanFrom [(1495, 732802834, 967458816), (1050, 268721938, 1088391168), (837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] 1500 250 =
    [(1495, 732802834, 967458816), (1050, 268721938, 1088391168), (837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] := by decide
theorem shard7 : scanFrom [(1495, 732802834, 967458816), (1050, 268721938, 1088391168), (837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] 1750 250 =
    [(1495, 732802834, 967458816), (1050, 268721938, 1088391168), (837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] := by decide
end CollatzConjecture.B19OccurrenceEval
