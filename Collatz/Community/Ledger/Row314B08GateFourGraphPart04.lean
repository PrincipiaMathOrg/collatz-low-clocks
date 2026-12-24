import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets1
import Collatz.Community.Ledger.Row314CompFivePackets2

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk96_checks : Checks (ofList valid96) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk97_checks : Checks (ofList valid97) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk98_checks : Checks (ofList valid98) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk99_checks : Checks (ofList valid99) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk100_checks : Checks (ofList valid100) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk101_checks : Checks (ofList valid101) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk102_checks : Checks (ofList valid102) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk103_checks : Checks (ofList valid103) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk104_checks : Checks (ofList valid104) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk105_checks : Checks (ofList valid105) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk106_checks : Checks (ofList valid106) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk107_checks : Checks (ofList valid107) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk108_checks : Checks (ofList valid108) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk109_checks : Checks (ofList valid109) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk110_checks : Checks (ofList valid110) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk111_checks : Checks (ofList valid111) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk112_checks : Checks (ofList valid112) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk113_checks : Checks (ofList valid113) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk114_checks : Checks (ofList valid114) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk115_checks : Checks (ofList valid115) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk116_checks : Checks (ofList valid116) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk117_checks : Checks (ofList valid117) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk118_checks : Checks (ofList valid118) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk119_checks : Checks (ofList valid119) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part4 : Checks (append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk96_checks (append_checks chunk97_checks chunk98_checks)) (append_checks chunk99_checks (append_checks chunk100_checks chunk101_checks))) (append_checks (append_checks chunk102_checks (append_checks chunk103_checks chunk104_checks)) (append_checks chunk105_checks (append_checks chunk106_checks chunk107_checks)))) (append_checks (append_checks (append_checks chunk108_checks (append_checks chunk109_checks chunk110_checks)) (append_checks chunk111_checks (append_checks chunk112_checks chunk113_checks))) (append_checks (append_checks chunk114_checks (append_checks chunk115_checks chunk116_checks)) (append_checks chunk117_checks (append_checks chunk118_checks chunk119_checks)))))

#print axioms part4

end CollatzConjecture.Row314B08GateFourGraph
