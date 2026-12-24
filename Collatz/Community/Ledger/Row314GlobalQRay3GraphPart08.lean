import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets4

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk192_checks : Checks (ofList valid192) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk193_checks : Checks (ofList valid193) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk194_checks : Checks (ofList valid194) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk195_checks : Checks (ofList valid195) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk196_checks : Checks (ofList valid196) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk197_checks : Checks (ofList valid197) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk198_checks : Checks (ofList valid198) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk199_checks : Checks (ofList valid199) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk200_checks : Checks (ofList valid200) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk201_checks : Checks (ofList valid201) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk202_checks : Checks (ofList valid202) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk203_checks : Checks (ofList valid203) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk204_checks : Checks (ofList valid204) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk205_checks : Checks (ofList valid205) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk206_checks : Checks (ofList valid206) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk207_checks : Checks (ofList valid207) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk208_checks : Checks (ofList valid208) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk209_checks : Checks (ofList valid209) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk210_checks : Checks (ofList valid210) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk211_checks : Checks (ofList valid211) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk212_checks : Checks (ofList valid212) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk213_checks : Checks (ofList valid213) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk214_checks : Checks (ofList valid214) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk215_checks : Checks (ofList valid215) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part8 : Checks (append (append (append (append (ofList valid192) (append (ofList valid193) (ofList valid194))) (append (ofList valid195) (append (ofList valid196) (ofList valid197)))) (append (append (ofList valid198) (append (ofList valid199) (ofList valid200))) (append (ofList valid201) (append (ofList valid202) (ofList valid203))))) (append (append (append (ofList valid204) (append (ofList valid205) (ofList valid206))) (append (ofList valid207) (append (ofList valid208) (ofList valid209)))) (append (append (ofList valid210) (append (ofList valid211) (ofList valid212))) (append (ofList valid213) (append (ofList valid214) (ofList valid215)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk192_checks (append_checks chunk193_checks chunk194_checks)) (append_checks chunk195_checks (append_checks chunk196_checks chunk197_checks))) (append_checks (append_checks chunk198_checks (append_checks chunk199_checks chunk200_checks)) (append_checks chunk201_checks (append_checks chunk202_checks chunk203_checks)))) (append_checks (append_checks (append_checks chunk204_checks (append_checks chunk205_checks chunk206_checks)) (append_checks chunk207_checks (append_checks chunk208_checks chunk209_checks))) (append_checks (append_checks chunk210_checks (append_checks chunk211_checks chunk212_checks)) (append_checks chunk213_checks (append_checks chunk214_checks chunk215_checks)))))

#print axioms part8

end CollatzConjecture.Row314GlobalQRay3Graph
