import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets11
import Collatz.Community.Ledger.Row314CompFivePackets12

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk552_checks : Checks (ofList valid552) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk553_checks : Checks (ofList valid553) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk554_checks : Checks (ofList valid554) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk555_checks : Checks (ofList valid555) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk556_checks : Checks (ofList valid556) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk557_checks : Checks (ofList valid557) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk558_checks : Checks (ofList valid558) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk559_checks : Checks (ofList valid559) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk560_checks : Checks (ofList valid560) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk561_checks : Checks (ofList valid561) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk562_checks : Checks (ofList valid562) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk563_checks : Checks (ofList valid563) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk564_checks : Checks (ofList valid564) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk565_checks : Checks (ofList valid565) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk566_checks : Checks (ofList valid566) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk567_checks : Checks (ofList valid567) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk568_checks : Checks (ofList valid568) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk569_checks : Checks (ofList valid569) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk570_checks : Checks (ofList valid570) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk571_checks : Checks (ofList valid571) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk572_checks : Checks (ofList valid572) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk573_checks : Checks (ofList valid573) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk574_checks : Checks (ofList valid574) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk575_checks : Checks (ofList valid575) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part23 : Checks (append (append (append (append (ofList valid552) (append (ofList valid553) (ofList valid554))) (append (ofList valid555) (append (ofList valid556) (ofList valid557)))) (append (append (ofList valid558) (append (ofList valid559) (ofList valid560))) (append (ofList valid561) (append (ofList valid562) (ofList valid563))))) (append (append (append (ofList valid564) (append (ofList valid565) (ofList valid566))) (append (ofList valid567) (append (ofList valid568) (ofList valid569)))) (append (append (ofList valid570) (append (ofList valid571) (ofList valid572))) (append (ofList valid573) (append (ofList valid574) (ofList valid575)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk552_checks (append_checks chunk553_checks chunk554_checks)) (append_checks chunk555_checks (append_checks chunk556_checks chunk557_checks))) (append_checks (append_checks chunk558_checks (append_checks chunk559_checks chunk560_checks)) (append_checks chunk561_checks (append_checks chunk562_checks chunk563_checks)))) (append_checks (append_checks (append_checks chunk564_checks (append_checks chunk565_checks chunk566_checks)) (append_checks chunk567_checks (append_checks chunk568_checks chunk569_checks))) (append_checks (append_checks chunk570_checks (append_checks chunk571_checks chunk572_checks)) (append_checks chunk573_checks (append_checks chunk574_checks chunk575_checks)))))

#print axioms part23

end CollatzConjecture.Row314B08GateFourGraph
