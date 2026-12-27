import Mathlib
import Collatz.Community.Ledger.B19OccurrenceDP
import Collatz.Community.Ledger.B19OccurrenceEvalS0203

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

namespace CollatzConjecture.B19OccurrenceEval

open CollatzConjecture.B19OccurrenceDP
open CollatzConjecture.Row314CompFiveGraph (Used)
theorem shard4 : scanFrom [(837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] 1000 250 =
    [(1050, 268721938, 1088391168), (837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] := by decide
theorem shard5 : scanFrom [(1050, 268721938, 1088391168), (837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] 1250 250 =
    [(1495, 732802834, 967458816), (1050, 268721938, 1088391168), (837, 70127117074, 132239526912), (143, 4262383378, 4353564672)] := by decide
end CollatzConjecture.B19OccurrenceEval
