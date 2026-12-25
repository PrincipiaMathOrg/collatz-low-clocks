import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets12

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk576_checks : Checks (ofList valid576) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk577_checks : Checks (ofList valid577) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk578_checks : Checks (ofList valid578) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk579_checks : Checks (ofList valid579) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk580_checks : Checks (ofList valid580) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk581_checks : Checks (ofList valid581) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk582_checks : Checks (ofList valid582) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk583_checks : Checks (ofList valid583) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk584_checks : Checks (ofList valid584) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk585_checks : Checks (ofList valid585) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk586_checks : Checks (ofList valid586) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk587_checks : Checks (ofList valid587) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk588_checks : Checks (ofList valid588) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk589_checks : Checks (ofList valid589) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk590_checks : Checks (ofList valid590) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk591_checks : Checks (ofList valid591) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk592_checks : Checks (ofList valid592) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk593_checks : Checks (ofList valid593) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk594_checks : Checks (ofList valid594) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk595_checks : Checks (ofList valid595) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk596_checks : Checks (ofList valid596) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk597_checks : Checks (ofList valid597) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk598_checks : Checks (ofList valid598) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk599_checks : Checks (ofList valid599) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part24 : Checks (append (append (append (append (ofList valid576) (append (ofList valid577) (ofList valid578))) (append (ofList valid579) (append (ofList valid580) (ofList valid581)))) (append (append (ofList valid582) (append (ofList valid583) (ofList valid584))) (append (ofList valid585) (append (ofList valid586) (ofList valid587))))) (append (append (append (ofList valid588) (append (ofList valid589) (ofList valid590))) (append (ofList valid591) (append (ofList valid592) (ofList valid593)))) (append (append (ofList valid594) (append (ofList valid595) (ofList valid596))) (append (ofList valid597) (append (ofList valid598) (ofList valid599)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk576_checks (append_checks chunk577_checks chunk578_checks)) (append_checks chunk579_checks (append_checks chunk580_checks chunk581_checks))) (append_checks (append_checks chunk582_checks (append_checks chunk583_checks chunk584_checks)) (append_checks chunk585_checks (append_checks chunk586_checks chunk587_checks)))) (append_checks (append_checks (append_checks chunk588_checks (append_checks chunk589_checks chunk590_checks)) (append_checks chunk591_checks (append_checks chunk592_checks chunk593_checks))) (append_checks (append_checks chunk594_checks (append_checks chunk595_checks chunk596_checks)) (append_checks chunk597_checks (append_checks chunk598_checks chunk599_checks)))))

#print axioms part24

end CollatzConjecture.Row314B08GateFourGraph
