import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets10

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk480_checks : Checks (ofList valid480) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk481_checks : Checks (ofList valid481) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk482_checks : Checks (ofList valid482) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk483_checks : Checks (ofList valid483) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk484_checks : Checks (ofList valid484) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk485_checks : Checks (ofList valid485) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk486_checks : Checks (ofList valid486) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk487_checks : Checks (ofList valid487) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk488_checks : Checks (ofList valid488) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk489_checks : Checks (ofList valid489) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk490_checks : Checks (ofList valid490) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk491_checks : Checks (ofList valid491) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk492_checks : Checks (ofList valid492) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk493_checks : Checks (ofList valid493) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk494_checks : Checks (ofList valid494) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk495_checks : Checks (ofList valid495) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk496_checks : Checks (ofList valid496) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk497_checks : Checks (ofList valid497) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk498_checks : Checks (ofList valid498) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk499_checks : Checks (ofList valid499) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk500_checks : Checks (ofList valid500) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk501_checks : Checks (ofList valid501) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk502_checks : Checks (ofList valid502) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk503_checks : Checks (ofList valid503) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part20 : Checks (append (append (append (append (ofList valid480) (append (ofList valid481) (ofList valid482))) (append (ofList valid483) (append (ofList valid484) (ofList valid485)))) (append (append (ofList valid486) (append (ofList valid487) (ofList valid488))) (append (ofList valid489) (append (ofList valid490) (ofList valid491))))) (append (append (append (ofList valid492) (append (ofList valid493) (ofList valid494))) (append (ofList valid495) (append (ofList valid496) (ofList valid497)))) (append (append (ofList valid498) (append (ofList valid499) (ofList valid500))) (append (ofList valid501) (append (ofList valid502) (ofList valid503)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk480_checks (append_checks chunk481_checks chunk482_checks)) (append_checks chunk483_checks (append_checks chunk484_checks chunk485_checks))) (append_checks (append_checks chunk486_checks (append_checks chunk487_checks chunk488_checks)) (append_checks chunk489_checks (append_checks chunk490_checks chunk491_checks)))) (append_checks (append_checks (append_checks chunk492_checks (append_checks chunk493_checks chunk494_checks)) (append_checks chunk495_checks (append_checks chunk496_checks chunk497_checks))) (append_checks (append_checks chunk498_checks (append_checks chunk499_checks chunk500_checks)) (append_checks chunk501_checks (append_checks chunk502_checks chunk503_checks)))))

#print axioms part20

end CollatzConjecture.Row314GlobalQRay3Graph
