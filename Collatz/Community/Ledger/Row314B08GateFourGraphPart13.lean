import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets6
import Collatz.Community.Ledger.Row314CompFivePackets7

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk312_checks : Checks (ofList valid312) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk313_checks : Checks (ofList valid313) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk314_checks : Checks (ofList valid314) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk315_checks : Checks (ofList valid315) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk316_checks : Checks (ofList valid316) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk317_checks : Checks (ofList valid317) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk318_checks : Checks (ofList valid318) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk319_checks : Checks (ofList valid319) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk320_checks : Checks (ofList valid320) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk321_checks : Checks (ofList valid321) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk322_checks : Checks (ofList valid322) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk323_checks : Checks (ofList valid323) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk324_checks : Checks (ofList valid324) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk325_checks : Checks (ofList valid325) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk326_checks : Checks (ofList valid326) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk327_checks : Checks (ofList valid327) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk328_checks : Checks (ofList valid328) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk329_checks : Checks (ofList valid329) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk330_checks : Checks (ofList valid330) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk331_checks : Checks (ofList valid331) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk332_checks : Checks (ofList valid332) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk333_checks : Checks (ofList valid333) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk334_checks : Checks (ofList valid334) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk335_checks : Checks (ofList valid335) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part13 : Checks (append (append (append (append (ofList valid312) (append (ofList valid313) (ofList valid314))) (append (ofList valid315) (append (ofList valid316) (ofList valid317)))) (append (append (ofList valid318) (append (ofList valid319) (ofList valid320))) (append (ofList valid321) (append (ofList valid322) (ofList valid323))))) (append (append (append (ofList valid324) (append (ofList valid325) (ofList valid326))) (append (ofList valid327) (append (ofList valid328) (ofList valid329)))) (append (append (ofList valid330) (append (ofList valid331) (ofList valid332))) (append (ofList valid333) (append (ofList valid334) (ofList valid335)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk312_checks (append_checks chunk313_checks chunk314_checks)) (append_checks chunk315_checks (append_checks chunk316_checks chunk317_checks))) (append_checks (append_checks chunk318_checks (append_checks chunk319_checks chunk320_checks)) (append_checks chunk321_checks (append_checks chunk322_checks chunk323_checks)))) (append_checks (append_checks (append_checks chunk324_checks (append_checks chunk325_checks chunk326_checks)) (append_checks chunk327_checks (append_checks chunk328_checks chunk329_checks))) (append_checks (append_checks chunk330_checks (append_checks chunk331_checks chunk332_checks)) (append_checks chunk333_checks (append_checks chunk334_checks chunk335_checks)))))

#print axioms part13

end CollatzConjecture.Row314B08GateFourGraph
