import Collatz.Community.Ledger.Row314B08GateFourGraphFirst

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk1_checks : Checks (ofList valid1) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk2_checks : Checks (ofList valid2) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk3_checks : Checks (ofList valid3) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk4_checks : Checks (ofList valid4) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk5_checks : Checks (ofList valid5) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk6_checks : Checks (ofList valid6) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk7_checks : Checks (ofList valid7) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk8_checks : Checks (ofList valid8) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk9_checks : Checks (ofList valid9) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk10_checks : Checks (ofList valid10) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk11_checks : Checks (ofList valid11) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk12_checks : Checks (ofList valid12) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk13_checks : Checks (ofList valid13) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk14_checks : Checks (ofList valid14) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk15_checks : Checks (ofList valid15) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk16_checks : Checks (ofList valid16) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk17_checks : Checks (ofList valid17) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk18_checks : Checks (ofList valid18) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk19_checks : Checks (ofList valid19) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk20_checks : Checks (ofList valid20) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk21_checks : Checks (ofList valid21) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk22_checks : Checks (ofList valid22) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk23_checks : Checks (ofList valid23) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part0 : Checks (append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks first (append_checks chunk1_checks chunk2_checks)) (append_checks chunk3_checks (append_checks chunk4_checks chunk5_checks))) (append_checks (append_checks chunk6_checks (append_checks chunk7_checks chunk8_checks)) (append_checks chunk9_checks (append_checks chunk10_checks chunk11_checks)))) (append_checks (append_checks (append_checks chunk12_checks (append_checks chunk13_checks chunk14_checks)) (append_checks chunk15_checks (append_checks chunk16_checks chunk17_checks))) (append_checks (append_checks chunk18_checks (append_checks chunk19_checks chunk20_checks)) (append_checks chunk21_checks (append_checks chunk22_checks chunk23_checks)))))

#print axioms part0

end CollatzConjecture.Row314B08GateFourGraph
