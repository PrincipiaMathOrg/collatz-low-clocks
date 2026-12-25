import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets7
import Collatz.Community.Ledger.Row314CompFivePackets8

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk360_checks : Checks (ofList valid360) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk361_checks : Checks (ofList valid361) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk362_checks : Checks (ofList valid362) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk363_checks : Checks (ofList valid363) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk364_checks : Checks (ofList valid364) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk365_checks : Checks (ofList valid365) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk366_checks : Checks (ofList valid366) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk367_checks : Checks (ofList valid367) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk368_checks : Checks (ofList valid368) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk369_checks : Checks (ofList valid369) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk370_checks : Checks (ofList valid370) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk371_checks : Checks (ofList valid371) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk372_checks : Checks (ofList valid372) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk373_checks : Checks (ofList valid373) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk374_checks : Checks (ofList valid374) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk375_checks : Checks (ofList valid375) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk376_checks : Checks (ofList valid376) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk377_checks : Checks (ofList valid377) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk378_checks : Checks (ofList valid378) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk379_checks : Checks (ofList valid379) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk380_checks : Checks (ofList valid380) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk381_checks : Checks (ofList valid381) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk382_checks : Checks (ofList valid382) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk383_checks : Checks (ofList valid383) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part15 : Checks (append (append (append (append (ofList valid360) (append (ofList valid361) (ofList valid362))) (append (ofList valid363) (append (ofList valid364) (ofList valid365)))) (append (append (ofList valid366) (append (ofList valid367) (ofList valid368))) (append (ofList valid369) (append (ofList valid370) (ofList valid371))))) (append (append (append (ofList valid372) (append (ofList valid373) (ofList valid374))) (append (ofList valid375) (append (ofList valid376) (ofList valid377)))) (append (append (ofList valid378) (append (ofList valid379) (ofList valid380))) (append (ofList valid381) (append (ofList valid382) (ofList valid383)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk360_checks (append_checks chunk361_checks chunk362_checks)) (append_checks chunk363_checks (append_checks chunk364_checks chunk365_checks))) (append_checks (append_checks chunk366_checks (append_checks chunk367_checks chunk368_checks)) (append_checks chunk369_checks (append_checks chunk370_checks chunk371_checks)))) (append_checks (append_checks (append_checks chunk372_checks (append_checks chunk373_checks chunk374_checks)) (append_checks chunk375_checks (append_checks chunk376_checks chunk377_checks))) (append_checks (append_checks chunk378_checks (append_checks chunk379_checks chunk380_checks)) (append_checks chunk381_checks (append_checks chunk382_checks chunk383_checks)))))

#print axioms part15

end CollatzConjecture.Row314GlobalQRay3Graph
