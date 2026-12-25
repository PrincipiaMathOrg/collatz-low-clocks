import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314CompFivePackets0

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData (header)
open Row314CheckedSegments (Segment ofList append)

abbrev target : Ray := (864407314, 5435817984)
abbrev emptyRows : ℕ → List Ray := fun _ => []
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

theorem first : Checks (ofList Row314CompFiveData.valid0) target emptyRows := by
  apply ofList_checks
  decide +kernel

#print axioms first

end CollatzConjecture.Row314B08GateFourGraph
