import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets1

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk72_checks : Checks (ofList valid72) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk73_checks : Checks (ofList valid73) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk74_checks : Checks (ofList valid74) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk75_checks : Checks (ofList valid75) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk76_checks : Checks (ofList valid76) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk77_checks : Checks (ofList valid77) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk78_checks : Checks (ofList valid78) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk79_checks : Checks (ofList valid79) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk80_checks : Checks (ofList valid80) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk81_checks : Checks (ofList valid81) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk82_checks : Checks (ofList valid82) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk83_checks : Checks (ofList valid83) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk84_checks : Checks (ofList valid84) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk85_checks : Checks (ofList valid85) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk86_checks : Checks (ofList valid86) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk87_checks : Checks (ofList valid87) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk88_checks : Checks (ofList valid88) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk89_checks : Checks (ofList valid89) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk90_checks : Checks (ofList valid90) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk91_checks : Checks (ofList valid91) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk92_checks : Checks (ofList valid92) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk93_checks : Checks (ofList valid93) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk94_checks : Checks (ofList valid94) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk95_checks : Checks (ofList valid95) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part3 : Checks (append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk72_checks (append_checks chunk73_checks chunk74_checks)) (append_checks chunk75_checks (append_checks chunk76_checks chunk77_checks))) (append_checks (append_checks chunk78_checks (append_checks chunk79_checks chunk80_checks)) (append_checks chunk81_checks (append_checks chunk82_checks chunk83_checks)))) (append_checks (append_checks (append_checks chunk84_checks (append_checks chunk85_checks chunk86_checks)) (append_checks chunk87_checks (append_checks chunk88_checks chunk89_checks))) (append_checks (append_checks chunk90_checks (append_checks chunk91_checks chunk92_checks)) (append_checks chunk93_checks (append_checks chunk94_checks chunk95_checks)))))

#print axioms part3

end CollatzConjecture.Row314B08GateFourGraph
