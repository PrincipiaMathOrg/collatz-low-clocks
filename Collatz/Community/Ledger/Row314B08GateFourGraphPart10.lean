import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets5

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk240_checks : Checks (ofList valid240) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk241_checks : Checks (ofList valid241) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk242_checks : Checks (ofList valid242) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk243_checks : Checks (ofList valid243) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk244_checks : Checks (ofList valid244) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk245_checks : Checks (ofList valid245) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk246_checks : Checks (ofList valid246) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk247_checks : Checks (ofList valid247) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk248_checks : Checks (ofList valid248) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk249_checks : Checks (ofList valid249) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk250_checks : Checks (ofList valid250) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk251_checks : Checks (ofList valid251) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk252_checks : Checks (ofList valid252) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk253_checks : Checks (ofList valid253) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk254_checks : Checks (ofList valid254) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk255_checks : Checks (ofList valid255) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk256_checks : Checks (ofList valid256) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk257_checks : Checks (ofList valid257) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk258_checks : Checks (ofList valid258) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk259_checks : Checks (ofList valid259) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk260_checks : Checks (ofList valid260) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk261_checks : Checks (ofList valid261) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk262_checks : Checks (ofList valid262) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk263_checks : Checks (ofList valid263) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part10 : Checks (append (append (append (append (ofList valid240) (append (ofList valid241) (ofList valid242))) (append (ofList valid243) (append (ofList valid244) (ofList valid245)))) (append (append (ofList valid246) (append (ofList valid247) (ofList valid248))) (append (ofList valid249) (append (ofList valid250) (ofList valid251))))) (append (append (append (ofList valid252) (append (ofList valid253) (ofList valid254))) (append (ofList valid255) (append (ofList valid256) (ofList valid257)))) (append (append (ofList valid258) (append (ofList valid259) (ofList valid260))) (append (ofList valid261) (append (ofList valid262) (ofList valid263)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk240_checks (append_checks chunk241_checks chunk242_checks)) (append_checks chunk243_checks (append_checks chunk244_checks chunk245_checks))) (append_checks (append_checks chunk246_checks (append_checks chunk247_checks chunk248_checks)) (append_checks chunk249_checks (append_checks chunk250_checks chunk251_checks)))) (append_checks (append_checks (append_checks chunk252_checks (append_checks chunk253_checks chunk254_checks)) (append_checks chunk255_checks (append_checks chunk256_checks chunk257_checks))) (append_checks (append_checks chunk258_checks (append_checks chunk259_checks chunk260_checks)) (append_checks chunk261_checks (append_checks chunk262_checks chunk263_checks)))))

#print axioms part10

end CollatzConjecture.Row314B08GateFourGraph
