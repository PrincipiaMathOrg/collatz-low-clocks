import Collatz.Community.Ledger.Row314B08GateFourGraphFirst

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk24_checks : Checks (ofList valid24) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk25_checks : Checks (ofList valid25) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk26_checks : Checks (ofList valid26) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk27_checks : Checks (ofList valid27) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk28_checks : Checks (ofList valid28) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk29_checks : Checks (ofList valid29) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk30_checks : Checks (ofList valid30) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk31_checks : Checks (ofList valid31) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk32_checks : Checks (ofList valid32) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk33_checks : Checks (ofList valid33) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk34_checks : Checks (ofList valid34) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk35_checks : Checks (ofList valid35) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk36_checks : Checks (ofList valid36) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk37_checks : Checks (ofList valid37) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk38_checks : Checks (ofList valid38) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk39_checks : Checks (ofList valid39) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk40_checks : Checks (ofList valid40) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk41_checks : Checks (ofList valid41) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk42_checks : Checks (ofList valid42) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk43_checks : Checks (ofList valid43) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk44_checks : Checks (ofList valid44) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk45_checks : Checks (ofList valid45) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk46_checks : Checks (ofList valid46) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk47_checks : Checks (ofList valid47) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part1 : Checks (append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk24_checks (append_checks chunk25_checks chunk26_checks)) (append_checks chunk27_checks (append_checks chunk28_checks chunk29_checks))) (append_checks (append_checks chunk30_checks (append_checks chunk31_checks chunk32_checks)) (append_checks chunk33_checks (append_checks chunk34_checks chunk35_checks)))) (append_checks (append_checks (append_checks chunk36_checks (append_checks chunk37_checks chunk38_checks)) (append_checks chunk39_checks (append_checks chunk40_checks chunk41_checks))) (append_checks (append_checks chunk42_checks (append_checks chunk43_checks chunk44_checks)) (append_checks chunk45_checks (append_checks chunk46_checks chunk47_checks)))))

#print axioms part1

end CollatzConjecture.Row314B08GateFourGraph
