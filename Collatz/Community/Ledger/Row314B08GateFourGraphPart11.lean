import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets5
import Collatz.Community.Ledger.Row314CompFivePackets6

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk264_checks : Checks (ofList valid264) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk265_checks : Checks (ofList valid265) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk266_checks : Checks (ofList valid266) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk267_checks : Checks (ofList valid267) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk268_checks : Checks (ofList valid268) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk269_checks : Checks (ofList valid269) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk270_checks : Checks (ofList valid270) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk271_checks : Checks (ofList valid271) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk272_checks : Checks (ofList valid272) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk273_checks : Checks (ofList valid273) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk274_checks : Checks (ofList valid274) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk275_checks : Checks (ofList valid275) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk276_checks : Checks (ofList valid276) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk277_checks : Checks (ofList valid277) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk278_checks : Checks (ofList valid278) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk279_checks : Checks (ofList valid279) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk280_checks : Checks (ofList valid280) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk281_checks : Checks (ofList valid281) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk282_checks : Checks (ofList valid282) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk283_checks : Checks (ofList valid283) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk284_checks : Checks (ofList valid284) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk285_checks : Checks (ofList valid285) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk286_checks : Checks (ofList valid286) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk287_checks : Checks (ofList valid287) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part11 : Checks (append (append (append (append (ofList valid264) (append (ofList valid265) (ofList valid266))) (append (ofList valid267) (append (ofList valid268) (ofList valid269)))) (append (append (ofList valid270) (append (ofList valid271) (ofList valid272))) (append (ofList valid273) (append (ofList valid274) (ofList valid275))))) (append (append (append (ofList valid276) (append (ofList valid277) (ofList valid278))) (append (ofList valid279) (append (ofList valid280) (ofList valid281)))) (append (append (ofList valid282) (append (ofList valid283) (ofList valid284))) (append (ofList valid285) (append (ofList valid286) (ofList valid287)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk264_checks (append_checks chunk265_checks chunk266_checks)) (append_checks chunk267_checks (append_checks chunk268_checks chunk269_checks))) (append_checks (append_checks chunk270_checks (append_checks chunk271_checks chunk272_checks)) (append_checks chunk273_checks (append_checks chunk274_checks chunk275_checks)))) (append_checks (append_checks (append_checks chunk276_checks (append_checks chunk277_checks chunk278_checks)) (append_checks chunk279_checks (append_checks chunk280_checks chunk281_checks))) (append_checks (append_checks chunk282_checks (append_checks chunk283_checks chunk284_checks)) (append_checks chunk285_checks (append_checks chunk286_checks chunk287_checks)))))

#print axioms part11

end CollatzConjecture.Row314B08GateFourGraph
