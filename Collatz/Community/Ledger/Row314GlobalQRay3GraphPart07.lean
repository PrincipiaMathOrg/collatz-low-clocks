import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets3
import Collatz.Community.Ledger.Row314CompFivePackets4

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk168_checks : Checks (ofList valid168) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk169_checks : Checks (ofList valid169) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk170_checks : Checks (ofList valid170) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk171_checks : Checks (ofList valid171) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk172_checks : Checks (ofList valid172) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk173_checks : Checks (ofList valid173) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk174_checks : Checks (ofList valid174) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk175_checks : Checks (ofList valid175) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk176_checks : Checks (ofList valid176) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk177_checks : Checks (ofList valid177) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk178_checks : Checks (ofList valid178) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk179_checks : Checks (ofList valid179) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk180_checks : Checks (ofList valid180) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk181_checks : Checks (ofList valid181) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk182_checks : Checks (ofList valid182) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk183_checks : Checks (ofList valid183) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk184_checks : Checks (ofList valid184) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk185_checks : Checks (ofList valid185) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk186_checks : Checks (ofList valid186) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk187_checks : Checks (ofList valid187) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk188_checks : Checks (ofList valid188) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk189_checks : Checks (ofList valid189) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk190_checks : Checks (ofList valid190) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk191_checks : Checks (ofList valid191) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part7 : Checks (append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk168_checks (append_checks chunk169_checks chunk170_checks)) (append_checks chunk171_checks (append_checks chunk172_checks chunk173_checks))) (append_checks (append_checks chunk174_checks (append_checks chunk175_checks chunk176_checks)) (append_checks chunk177_checks (append_checks chunk178_checks chunk179_checks)))) (append_checks (append_checks (append_checks chunk180_checks (append_checks chunk181_checks chunk182_checks)) (append_checks chunk183_checks (append_checks chunk184_checks chunk185_checks))) (append_checks (append_checks chunk186_checks (append_checks chunk187_checks chunk188_checks)) (append_checks chunk189_checks (append_checks chunk190_checks chunk191_checks)))))

#print axioms part7

end CollatzConjecture.Row314GlobalQRay3Graph
