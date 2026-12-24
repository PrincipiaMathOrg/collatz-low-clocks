import Collatz.Community.Ledger.Row314B08GateFourGraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets8

namespace CollatzConjecture.Row314B08GateFourGraph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk384_checks : Checks (ofList valid384) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk385_checks : Checks (ofList valid385) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk386_checks : Checks (ofList valid386) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk387_checks : Checks (ofList valid387) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk388_checks : Checks (ofList valid388) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk389_checks : Checks (ofList valid389) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk390_checks : Checks (ofList valid390) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk391_checks : Checks (ofList valid391) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk392_checks : Checks (ofList valid392) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk393_checks : Checks (ofList valid393) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk394_checks : Checks (ofList valid394) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk395_checks : Checks (ofList valid395) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk396_checks : Checks (ofList valid396) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk397_checks : Checks (ofList valid397) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk398_checks : Checks (ofList valid398) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk399_checks : Checks (ofList valid399) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk400_checks : Checks (ofList valid400) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk401_checks : Checks (ofList valid401) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk402_checks : Checks (ofList valid402) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk403_checks : Checks (ofList valid403) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk404_checks : Checks (ofList valid404) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk405_checks : Checks (ofList valid405) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk406_checks : Checks (ofList valid406) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk407_checks : Checks (ofList valid407) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part16 : Checks (append (append (append (append (ofList valid384) (append (ofList valid385) (ofList valid386))) (append (ofList valid387) (append (ofList valid388) (ofList valid389)))) (append (append (ofList valid390) (append (ofList valid391) (ofList valid392))) (append (ofList valid393) (append (ofList valid394) (ofList valid395))))) (append (append (append (ofList valid396) (append (ofList valid397) (ofList valid398))) (append (ofList valid399) (append (ofList valid400) (ofList valid401)))) (append (append (ofList valid402) (append (ofList valid403) (ofList valid404))) (append (ofList valid405) (append (ofList valid406) (ofList valid407)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk384_checks (append_checks chunk385_checks chunk386_checks)) (append_checks chunk387_checks (append_checks chunk388_checks chunk389_checks))) (append_checks (append_checks chunk390_checks (append_checks chunk391_checks chunk392_checks)) (append_checks chunk393_checks (append_checks chunk394_checks chunk395_checks)))) (append_checks (append_checks (append_checks chunk396_checks (append_checks chunk397_checks chunk398_checks)) (append_checks chunk399_checks (append_checks chunk400_checks chunk401_checks))) (append_checks (append_checks chunk402_checks (append_checks chunk403_checks chunk404_checks)) (append_checks chunk405_checks (append_checks chunk406_checks chunk407_checks)))))

#print axioms part16

end CollatzConjecture.Row314B08GateFourGraph
