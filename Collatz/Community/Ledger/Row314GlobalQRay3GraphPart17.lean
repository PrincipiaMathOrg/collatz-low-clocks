import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets8
import Collatz.Community.Ledger.Row314CompFivePackets9

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk408_checks : Checks (ofList valid408) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk409_checks : Checks (ofList valid409) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk410_checks : Checks (ofList valid410) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk411_checks : Checks (ofList valid411) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk412_checks : Checks (ofList valid412) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk413_checks : Checks (ofList valid413) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk414_checks : Checks (ofList valid414) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk415_checks : Checks (ofList valid415) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk416_checks : Checks (ofList valid416) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk417_checks : Checks (ofList valid417) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk418_checks : Checks (ofList valid418) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk419_checks : Checks (ofList valid419) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk420_checks : Checks (ofList valid420) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk421_checks : Checks (ofList valid421) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk422_checks : Checks (ofList valid422) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk423_checks : Checks (ofList valid423) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk424_checks : Checks (ofList valid424) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk425_checks : Checks (ofList valid425) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk426_checks : Checks (ofList valid426) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk427_checks : Checks (ofList valid427) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk428_checks : Checks (ofList valid428) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk429_checks : Checks (ofList valid429) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk430_checks : Checks (ofList valid430) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk431_checks : Checks (ofList valid431) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part17 : Checks (append (append (append (append (ofList valid408) (append (ofList valid409) (ofList valid410))) (append (ofList valid411) (append (ofList valid412) (ofList valid413)))) (append (append (ofList valid414) (append (ofList valid415) (ofList valid416))) (append (ofList valid417) (append (ofList valid418) (ofList valid419))))) (append (append (append (ofList valid420) (append (ofList valid421) (ofList valid422))) (append (ofList valid423) (append (ofList valid424) (ofList valid425)))) (append (append (ofList valid426) (append (ofList valid427) (ofList valid428))) (append (ofList valid429) (append (ofList valid430) (ofList valid431)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk408_checks (append_checks chunk409_checks chunk410_checks)) (append_checks chunk411_checks (append_checks chunk412_checks chunk413_checks))) (append_checks (append_checks chunk414_checks (append_checks chunk415_checks chunk416_checks)) (append_checks chunk417_checks (append_checks chunk418_checks chunk419_checks)))) (append_checks (append_checks (append_checks chunk420_checks (append_checks chunk421_checks chunk422_checks)) (append_checks chunk423_checks (append_checks chunk424_checks chunk425_checks))) (append_checks (append_checks chunk426_checks (append_checks chunk427_checks chunk428_checks)) (append_checks chunk429_checks (append_checks chunk430_checks chunk431_checks)))))

#print axioms part17

end CollatzConjecture.Row314GlobalQRay3Graph
