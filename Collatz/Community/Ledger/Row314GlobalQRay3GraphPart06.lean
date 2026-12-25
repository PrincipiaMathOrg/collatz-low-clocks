import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets3

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk144_checks : Checks (ofList valid144) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk145_checks : Checks (ofList valid145) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk146_checks : Checks (ofList valid146) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk147_checks : Checks (ofList valid147) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk148_checks : Checks (ofList valid148) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk149_checks : Checks (ofList valid149) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk150_checks : Checks (ofList valid150) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk151_checks : Checks (ofList valid151) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk152_checks : Checks (ofList valid152) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk153_checks : Checks (ofList valid153) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk154_checks : Checks (ofList valid154) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk155_checks : Checks (ofList valid155) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk156_checks : Checks (ofList valid156) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk157_checks : Checks (ofList valid157) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk158_checks : Checks (ofList valid158) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk159_checks : Checks (ofList valid159) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk160_checks : Checks (ofList valid160) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk161_checks : Checks (ofList valid161) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk162_checks : Checks (ofList valid162) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk163_checks : Checks (ofList valid163) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk164_checks : Checks (ofList valid164) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk165_checks : Checks (ofList valid165) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk166_checks : Checks (ofList valid166) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk167_checks : Checks (ofList valid167) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part6 : Checks (append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk144_checks (append_checks chunk145_checks chunk146_checks)) (append_checks chunk147_checks (append_checks chunk148_checks chunk149_checks))) (append_checks (append_checks chunk150_checks (append_checks chunk151_checks chunk152_checks)) (append_checks chunk153_checks (append_checks chunk154_checks chunk155_checks)))) (append_checks (append_checks (append_checks chunk156_checks (append_checks chunk157_checks chunk158_checks)) (append_checks chunk159_checks (append_checks chunk160_checks chunk161_checks))) (append_checks (append_checks chunk162_checks (append_checks chunk163_checks chunk164_checks)) (append_checks chunk165_checks (append_checks chunk166_checks chunk167_checks)))))

#print axioms part6

end CollatzConjecture.Row314GlobalQRay3Graph
