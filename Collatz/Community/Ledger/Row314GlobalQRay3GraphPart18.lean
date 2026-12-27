import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets9

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk432_checks : Checks (ofList valid432) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk433_checks : Checks (ofList valid433) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk434_checks : Checks (ofList valid434) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk435_checks : Checks (ofList valid435) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk436_checks : Checks (ofList valid436) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk437_checks : Checks (ofList valid437) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk438_checks : Checks (ofList valid438) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk439_checks : Checks (ofList valid439) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk440_checks : Checks (ofList valid440) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk441_checks : Checks (ofList valid441) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk442_checks : Checks (ofList valid442) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk443_checks : Checks (ofList valid443) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk444_checks : Checks (ofList valid444) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk445_checks : Checks (ofList valid445) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk446_checks : Checks (ofList valid446) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk447_checks : Checks (ofList valid447) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk448_checks : Checks (ofList valid448) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk449_checks : Checks (ofList valid449) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk450_checks : Checks (ofList valid450) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk451_checks : Checks (ofList valid451) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk452_checks : Checks (ofList valid452) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk453_checks : Checks (ofList valid453) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk454_checks : Checks (ofList valid454) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk455_checks : Checks (ofList valid455) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part18 : Checks (append (append (append (append (ofList valid432) (append (ofList valid433) (ofList valid434))) (append (ofList valid435) (append (ofList valid436) (ofList valid437)))) (append (append (ofList valid438) (append (ofList valid439) (ofList valid440))) (append (ofList valid441) (append (ofList valid442) (ofList valid443))))) (append (append (append (ofList valid444) (append (ofList valid445) (ofList valid446))) (append (ofList valid447) (append (ofList valid448) (ofList valid449)))) (append (append (ofList valid450) (append (ofList valid451) (ofList valid452))) (append (ofList valid453) (append (ofList valid454) (ofList valid455)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk432_checks (append_checks chunk433_checks chunk434_checks)) (append_checks chunk435_checks (append_checks chunk436_checks chunk437_checks))) (append_checks (append_checks chunk438_checks (append_checks chunk439_checks chunk440_checks)) (append_checks chunk441_checks (append_checks chunk442_checks chunk443_checks)))) (append_checks (append_checks (append_checks chunk444_checks (append_checks chunk445_checks chunk446_checks)) (append_checks chunk447_checks (append_checks chunk448_checks chunk449_checks))) (append_checks (append_checks chunk450_checks (append_checks chunk451_checks chunk452_checks)) (append_checks chunk453_checks (append_checks chunk454_checks chunk455_checks)))))

#print axioms part18

end CollatzConjecture.Row314GlobalQRay3Graph
