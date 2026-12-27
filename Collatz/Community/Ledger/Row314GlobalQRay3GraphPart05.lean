import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets2
import Collatz.Community.Ledger.Row314CompFivePackets3

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk120_checks : Checks (ofList valid120) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk121_checks : Checks (ofList valid121) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk122_checks : Checks (ofList valid122) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk123_checks : Checks (ofList valid123) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk124_checks : Checks (ofList valid124) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk125_checks : Checks (ofList valid125) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk126_checks : Checks (ofList valid126) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk127_checks : Checks (ofList valid127) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk128_checks : Checks (ofList valid128) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk129_checks : Checks (ofList valid129) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk130_checks : Checks (ofList valid130) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk131_checks : Checks (ofList valid131) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk132_checks : Checks (ofList valid132) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk133_checks : Checks (ofList valid133) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk134_checks : Checks (ofList valid134) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk135_checks : Checks (ofList valid135) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk136_checks : Checks (ofList valid136) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk137_checks : Checks (ofList valid137) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk138_checks : Checks (ofList valid138) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk139_checks : Checks (ofList valid139) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk140_checks : Checks (ofList valid140) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk141_checks : Checks (ofList valid141) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk142_checks : Checks (ofList valid142) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk143_checks : Checks (ofList valid143) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part5 : Checks (append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk120_checks (append_checks chunk121_checks chunk122_checks)) (append_checks chunk123_checks (append_checks chunk124_checks chunk125_checks))) (append_checks (append_checks chunk126_checks (append_checks chunk127_checks chunk128_checks)) (append_checks chunk129_checks (append_checks chunk130_checks chunk131_checks)))) (append_checks (append_checks (append_checks chunk132_checks (append_checks chunk133_checks chunk134_checks)) (append_checks chunk135_checks (append_checks chunk136_checks chunk137_checks))) (append_checks (append_checks chunk138_checks (append_checks chunk139_checks chunk140_checks)) (append_checks chunk141_checks (append_checks chunk142_checks chunk143_checks)))))

#print axioms part5

end CollatzConjecture.Row314GlobalQRay3Graph
