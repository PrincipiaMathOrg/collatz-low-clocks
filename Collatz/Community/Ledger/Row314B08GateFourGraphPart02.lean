import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets1

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk48_checks : Checks (ofList valid48) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk49_checks : Checks (ofList valid49) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk50_checks : Checks (ofList valid50) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk51_checks : Checks (ofList valid51) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk52_checks : Checks (ofList valid52) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk53_checks : Checks (ofList valid53) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk54_checks : Checks (ofList valid54) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk55_checks : Checks (ofList valid55) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk56_checks : Checks (ofList valid56) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk57_checks : Checks (ofList valid57) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk58_checks : Checks (ofList valid58) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk59_checks : Checks (ofList valid59) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk60_checks : Checks (ofList valid60) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk61_checks : Checks (ofList valid61) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk62_checks : Checks (ofList valid62) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk63_checks : Checks (ofList valid63) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk64_checks : Checks (ofList valid64) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk65_checks : Checks (ofList valid65) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk66_checks : Checks (ofList valid66) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk67_checks : Checks (ofList valid67) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk68_checks : Checks (ofList valid68) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk69_checks : Checks (ofList valid69) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk70_checks : Checks (ofList valid70) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk71_checks : Checks (ofList valid71) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part2 : Checks (append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk48_checks (append_checks chunk49_checks chunk50_checks)) (append_checks chunk51_checks (append_checks chunk52_checks chunk53_checks))) (append_checks (append_checks chunk54_checks (append_checks chunk55_checks chunk56_checks)) (append_checks chunk57_checks (append_checks chunk58_checks chunk59_checks)))) (append_checks (append_checks (append_checks chunk60_checks (append_checks chunk61_checks chunk62_checks)) (append_checks chunk63_checks (append_checks chunk64_checks chunk65_checks))) (append_checks (append_checks chunk66_checks (append_checks chunk67_checks chunk68_checks)) (append_checks chunk69_checks (append_checks chunk70_checks chunk71_checks)))))

#print axioms part2

end CollatzConjecture.Row314B08GateFourGraph
