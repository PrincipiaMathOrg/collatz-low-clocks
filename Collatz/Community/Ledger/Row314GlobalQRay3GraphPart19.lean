import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets9
import Collatz.Community.Ledger.Row314CompFivePackets10

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk456_checks : Checks (ofList valid456) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk457_checks : Checks (ofList valid457) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk458_checks : Checks (ofList valid458) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk459_checks : Checks (ofList valid459) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk460_checks : Checks (ofList valid460) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk461_checks : Checks (ofList valid461) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk462_checks : Checks (ofList valid462) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk463_checks : Checks (ofList valid463) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk464_checks : Checks (ofList valid464) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk465_checks : Checks (ofList valid465) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk466_checks : Checks (ofList valid466) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk467_checks : Checks (ofList valid467) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk468_checks : Checks (ofList valid468) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk469_checks : Checks (ofList valid469) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk470_checks : Checks (ofList valid470) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk471_checks : Checks (ofList valid471) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk472_checks : Checks (ofList valid472) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk473_checks : Checks (ofList valid473) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk474_checks : Checks (ofList valid474) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk475_checks : Checks (ofList valid475) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk476_checks : Checks (ofList valid476) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk477_checks : Checks (ofList valid477) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk478_checks : Checks (ofList valid478) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk479_checks : Checks (ofList valid479) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part19 : Checks (append (append (append (append (ofList valid456) (append (ofList valid457) (ofList valid458))) (append (ofList valid459) (append (ofList valid460) (ofList valid461)))) (append (append (ofList valid462) (append (ofList valid463) (ofList valid464))) (append (ofList valid465) (append (ofList valid466) (ofList valid467))))) (append (append (append (ofList valid468) (append (ofList valid469) (ofList valid470))) (append (ofList valid471) (append (ofList valid472) (ofList valid473)))) (append (append (ofList valid474) (append (ofList valid475) (ofList valid476))) (append (ofList valid477) (append (ofList valid478) (ofList valid479)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk456_checks (append_checks chunk457_checks chunk458_checks)) (append_checks chunk459_checks (append_checks chunk460_checks chunk461_checks))) (append_checks (append_checks chunk462_checks (append_checks chunk463_checks chunk464_checks)) (append_checks chunk465_checks (append_checks chunk466_checks chunk467_checks)))) (append_checks (append_checks (append_checks chunk468_checks (append_checks chunk469_checks chunk470_checks)) (append_checks chunk471_checks (append_checks chunk472_checks chunk473_checks))) (append_checks (append_checks chunk474_checks (append_checks chunk475_checks chunk476_checks)) (append_checks chunk477_checks (append_checks chunk478_checks chunk479_checks)))))

#print axioms part19

end CollatzConjecture.Row314GlobalQRay3Graph
