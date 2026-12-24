import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets6

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk288_checks : Checks (ofList valid288) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk289_checks : Checks (ofList valid289) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk290_checks : Checks (ofList valid290) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk291_checks : Checks (ofList valid291) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk292_checks : Checks (ofList valid292) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk293_checks : Checks (ofList valid293) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk294_checks : Checks (ofList valid294) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk295_checks : Checks (ofList valid295) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk296_checks : Checks (ofList valid296) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk297_checks : Checks (ofList valid297) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk298_checks : Checks (ofList valid298) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk299_checks : Checks (ofList valid299) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk300_checks : Checks (ofList valid300) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk301_checks : Checks (ofList valid301) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk302_checks : Checks (ofList valid302) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk303_checks : Checks (ofList valid303) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk304_checks : Checks (ofList valid304) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk305_checks : Checks (ofList valid305) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk306_checks : Checks (ofList valid306) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk307_checks : Checks (ofList valid307) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk308_checks : Checks (ofList valid308) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk309_checks : Checks (ofList valid309) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk310_checks : Checks (ofList valid310) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk311_checks : Checks (ofList valid311) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part12 : Checks (append (append (append (append (ofList valid288) (append (ofList valid289) (ofList valid290))) (append (ofList valid291) (append (ofList valid292) (ofList valid293)))) (append (append (ofList valid294) (append (ofList valid295) (ofList valid296))) (append (ofList valid297) (append (ofList valid298) (ofList valid299))))) (append (append (append (ofList valid300) (append (ofList valid301) (ofList valid302))) (append (ofList valid303) (append (ofList valid304) (ofList valid305)))) (append (append (ofList valid306) (append (ofList valid307) (ofList valid308))) (append (ofList valid309) (append (ofList valid310) (ofList valid311)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk288_checks (append_checks chunk289_checks chunk290_checks)) (append_checks chunk291_checks (append_checks chunk292_checks chunk293_checks))) (append_checks (append_checks chunk294_checks (append_checks chunk295_checks chunk296_checks)) (append_checks chunk297_checks (append_checks chunk298_checks chunk299_checks)))) (append_checks (append_checks (append_checks chunk300_checks (append_checks chunk301_checks chunk302_checks)) (append_checks chunk303_checks (append_checks chunk304_checks chunk305_checks))) (append_checks (append_checks chunk306_checks (append_checks chunk307_checks chunk308_checks)) (append_checks chunk309_checks (append_checks chunk310_checks chunk311_checks)))))

#print axioms part12

end CollatzConjecture.Row314GlobalQRay3Graph
