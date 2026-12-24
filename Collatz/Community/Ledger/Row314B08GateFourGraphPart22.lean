import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets11

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk528_checks : Checks (ofList valid528) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk529_checks : Checks (ofList valid529) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk530_checks : Checks (ofList valid530) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk531_checks : Checks (ofList valid531) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk532_checks : Checks (ofList valid532) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk533_checks : Checks (ofList valid533) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk534_checks : Checks (ofList valid534) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk535_checks : Checks (ofList valid535) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk536_checks : Checks (ofList valid536) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk537_checks : Checks (ofList valid537) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk538_checks : Checks (ofList valid538) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk539_checks : Checks (ofList valid539) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk540_checks : Checks (ofList valid540) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk541_checks : Checks (ofList valid541) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk542_checks : Checks (ofList valid542) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk543_checks : Checks (ofList valid543) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk544_checks : Checks (ofList valid544) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk545_checks : Checks (ofList valid545) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk546_checks : Checks (ofList valid546) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk547_checks : Checks (ofList valid547) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk548_checks : Checks (ofList valid548) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk549_checks : Checks (ofList valid549) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk550_checks : Checks (ofList valid550) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk551_checks : Checks (ofList valid551) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part22 : Checks (append (append (append (append (ofList valid528) (append (ofList valid529) (ofList valid530))) (append (ofList valid531) (append (ofList valid532) (ofList valid533)))) (append (append (ofList valid534) (append (ofList valid535) (ofList valid536))) (append (ofList valid537) (append (ofList valid538) (ofList valid539))))) (append (append (append (ofList valid540) (append (ofList valid541) (ofList valid542))) (append (ofList valid543) (append (ofList valid544) (ofList valid545)))) (append (append (ofList valid546) (append (ofList valid547) (ofList valid548))) (append (ofList valid549) (append (ofList valid550) (ofList valid551)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk528_checks (append_checks chunk529_checks chunk530_checks)) (append_checks chunk531_checks (append_checks chunk532_checks chunk533_checks))) (append_checks (append_checks chunk534_checks (append_checks chunk535_checks chunk536_checks)) (append_checks chunk537_checks (append_checks chunk538_checks chunk539_checks)))) (append_checks (append_checks (append_checks chunk540_checks (append_checks chunk541_checks chunk542_checks)) (append_checks chunk543_checks (append_checks chunk544_checks chunk545_checks))) (append_checks (append_checks chunk546_checks (append_checks chunk547_checks chunk548_checks)) (append_checks chunk549_checks (append_checks chunk550_checks chunk551_checks)))))

#print axioms part22

end CollatzConjecture.Row314B08GateFourGraph
