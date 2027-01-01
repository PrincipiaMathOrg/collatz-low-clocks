import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets4
import Collatz.Community.Ledger.Row314CompFivePackets5

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk216_checks : Checks (ofList valid216) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk217_checks : Checks (ofList valid217) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk218_checks : Checks (ofList valid218) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk219_checks : Checks (ofList valid219) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk220_checks : Checks (ofList valid220) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk221_checks : Checks (ofList valid221) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk222_checks : Checks (ofList valid222) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk223_checks : Checks (ofList valid223) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk224_checks : Checks (ofList valid224) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk225_checks : Checks (ofList valid225) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk226_checks : Checks (ofList valid226) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk227_checks : Checks (ofList valid227) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk228_checks : Checks (ofList valid228) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk229_checks : Checks (ofList valid229) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk230_checks : Checks (ofList valid230) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk231_checks : Checks (ofList valid231) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk232_checks : Checks (ofList valid232) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk233_checks : Checks (ofList valid233) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk234_checks : Checks (ofList valid234) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk235_checks : Checks (ofList valid235) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk236_checks : Checks (ofList valid236) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk237_checks : Checks (ofList valid237) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk238_checks : Checks (ofList valid238) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk239_checks : Checks (ofList valid239) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part9 : Checks (append (append (append (append (ofList valid216) (append (ofList valid217) (ofList valid218))) (append (ofList valid219) (append (ofList valid220) (ofList valid221)))) (append (append (ofList valid222) (append (ofList valid223) (ofList valid224))) (append (ofList valid225) (append (ofList valid226) (ofList valid227))))) (append (append (append (ofList valid228) (append (ofList valid229) (ofList valid230))) (append (ofList valid231) (append (ofList valid232) (ofList valid233)))) (append (append (ofList valid234) (append (ofList valid235) (ofList valid236))) (append (ofList valid237) (append (ofList valid238) (ofList valid239)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk216_checks (append_checks chunk217_checks chunk218_checks)) (append_checks chunk219_checks (append_checks chunk220_checks chunk221_checks))) (append_checks (append_checks chunk222_checks (append_checks chunk223_checks chunk224_checks)) (append_checks chunk225_checks (append_checks chunk226_checks chunk227_checks)))) (append_checks (append_checks (append_checks chunk228_checks (append_checks chunk229_checks chunk230_checks)) (append_checks chunk231_checks (append_checks chunk232_checks chunk233_checks))) (append_checks (append_checks chunk234_checks (append_checks chunk235_checks chunk236_checks)) (append_checks chunk237_checks (append_checks chunk238_checks chunk239_checks)))))

#print axioms part9

end CollatzConjecture.Row314GlobalQRay3Graph
