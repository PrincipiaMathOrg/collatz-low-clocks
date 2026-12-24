import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets7

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk336_checks : Checks (ofList valid336) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk337_checks : Checks (ofList valid337) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk338_checks : Checks (ofList valid338) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk339_checks : Checks (ofList valid339) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk340_checks : Checks (ofList valid340) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk341_checks : Checks (ofList valid341) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk342_checks : Checks (ofList valid342) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk343_checks : Checks (ofList valid343) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk344_checks : Checks (ofList valid344) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk345_checks : Checks (ofList valid345) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk346_checks : Checks (ofList valid346) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk347_checks : Checks (ofList valid347) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk348_checks : Checks (ofList valid348) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk349_checks : Checks (ofList valid349) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk350_checks : Checks (ofList valid350) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk351_checks : Checks (ofList valid351) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk352_checks : Checks (ofList valid352) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk353_checks : Checks (ofList valid353) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk354_checks : Checks (ofList valid354) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk355_checks : Checks (ofList valid355) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk356_checks : Checks (ofList valid356) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk357_checks : Checks (ofList valid357) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk358_checks : Checks (ofList valid358) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk359_checks : Checks (ofList valid359) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part14 : Checks (append (append (append (append (ofList valid336) (append (ofList valid337) (ofList valid338))) (append (ofList valid339) (append (ofList valid340) (ofList valid341)))) (append (append (ofList valid342) (append (ofList valid343) (ofList valid344))) (append (ofList valid345) (append (ofList valid346) (ofList valid347))))) (append (append (append (ofList valid348) (append (ofList valid349) (ofList valid350))) (append (ofList valid351) (append (ofList valid352) (ofList valid353)))) (append (append (ofList valid354) (append (ofList valid355) (ofList valid356))) (append (ofList valid357) (append (ofList valid358) (ofList valid359)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk336_checks (append_checks chunk337_checks chunk338_checks)) (append_checks chunk339_checks (append_checks chunk340_checks chunk341_checks))) (append_checks (append_checks chunk342_checks (append_checks chunk343_checks chunk344_checks)) (append_checks chunk345_checks (append_checks chunk346_checks chunk347_checks)))) (append_checks (append_checks (append_checks chunk348_checks (append_checks chunk349_checks chunk350_checks)) (append_checks chunk351_checks (append_checks chunk352_checks chunk353_checks))) (append_checks (append_checks chunk354_checks (append_checks chunk355_checks chunk356_checks)) (append_checks chunk357_checks (append_checks chunk358_checks chunk359_checks)))))

#print axioms part14

end CollatzConjecture.Row314B08GateFourGraph
