import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets12
import Collatz.Community.Ledger.Row314CompFivePackets13

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk600_checks : Checks (ofList valid600) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk601_checks : Checks (ofList valid601) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk602_checks : Checks (ofList valid602) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk603_checks : Checks (ofList valid603) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk604_checks : Checks (ofList valid604) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk605_checks : Checks (ofList valid605) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk606_checks : Checks (ofList valid606) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk607_checks : Checks (ofList valid607) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk608_checks : Checks (ofList valid608) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk609_checks : Checks (ofList valid609) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk610_checks : Checks (ofList valid610) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk611_checks : Checks (ofList valid611) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk612_checks : Checks (ofList valid612) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk613_checks : Checks (ofList valid613) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk614_checks : Checks (ofList valid614) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk615_checks : Checks (ofList valid615) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk616_checks : Checks (ofList valid616) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk617_checks : Checks (ofList valid617) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk618_checks : Checks (ofList valid618) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk619_checks : Checks (ofList valid619) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk620_checks : Checks (ofList valid620) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part25 : Checks (append (append (append (append (ofList valid600) (ofList valid601)) (append (ofList valid602) (append (ofList valid603) (ofList valid604)))) (append (append (ofList valid605) (ofList valid606)) (append (ofList valid607) (append (ofList valid608) (ofList valid609))))) (append (append (append (ofList valid610) (ofList valid611)) (append (ofList valid612) (append (ofList valid613) (ofList valid614)))) (append (append (ofList valid615) (append (ofList valid616) (ofList valid617))) (append (ofList valid618) (append (ofList valid619) (ofList valid620)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk600_checks chunk601_checks) (append_checks chunk602_checks (append_checks chunk603_checks chunk604_checks))) (append_checks (append_checks chunk605_checks chunk606_checks) (append_checks chunk607_checks (append_checks chunk608_checks chunk609_checks)))) (append_checks (append_checks (append_checks chunk610_checks chunk611_checks) (append_checks chunk612_checks (append_checks chunk613_checks chunk614_checks))) (append_checks (append_checks chunk615_checks (append_checks chunk616_checks chunk617_checks)) (append_checks chunk618_checks (append_checks chunk619_checks chunk620_checks)))))

#print axioms part25

end CollatzConjecture.Row314B08GateFourGraph
