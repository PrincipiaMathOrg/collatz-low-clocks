import Collatz.Community.Ledger.Row314GlobalQRay3GraphFirst
import Collatz.Community.Ledger.Row314CompFivePackets10
import Collatz.Community.Ledger.Row314CompFivePackets11

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData
open Row314CheckedSegments (ofList append)

set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

private theorem chunk504_checks : Checks (ofList valid504) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk505_checks : Checks (ofList valid505) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk506_checks : Checks (ofList valid506) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk507_checks : Checks (ofList valid507) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk508_checks : Checks (ofList valid508) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk509_checks : Checks (ofList valid509) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk510_checks : Checks (ofList valid510) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk511_checks : Checks (ofList valid511) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk512_checks : Checks (ofList valid512) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk513_checks : Checks (ofList valid513) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk514_checks : Checks (ofList valid514) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk515_checks : Checks (ofList valid515) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk516_checks : Checks (ofList valid516) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk517_checks : Checks (ofList valid517) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk518_checks : Checks (ofList valid518) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk519_checks : Checks (ofList valid519) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk520_checks : Checks (ofList valid520) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk521_checks : Checks (ofList valid521) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk522_checks : Checks (ofList valid522) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk523_checks : Checks (ofList valid523) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk524_checks : Checks (ofList valid524) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk525_checks : Checks (ofList valid525) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk526_checks : Checks (ofList valid526) target emptyRows := by
  apply ofList_checks
  decide +kernel

private theorem chunk527_checks : Checks (ofList valid527) target emptyRows := by
  apply ofList_checks
  decide +kernel

theorem part21 : Checks (append (append (append (append (ofList valid504) (append (ofList valid505) (ofList valid506))) (append (ofList valid507) (append (ofList valid508) (ofList valid509)))) (append (append (ofList valid510) (append (ofList valid511) (ofList valid512))) (append (ofList valid513) (append (ofList valid514) (ofList valid515))))) (append (append (append (ofList valid516) (append (ofList valid517) (ofList valid518))) (append (ofList valid519) (append (ofList valid520) (ofList valid521)))) (append (append (ofList valid522) (append (ofList valid523) (ofList valid524))) (append (ofList valid525) (append (ofList valid526) (ofList valid527)))))) target emptyRows :=
  (append_checks (append_checks (append_checks (append_checks chunk504_checks (append_checks chunk505_checks chunk506_checks)) (append_checks chunk507_checks (append_checks chunk508_checks chunk509_checks))) (append_checks (append_checks chunk510_checks (append_checks chunk511_checks chunk512_checks)) (append_checks chunk513_checks (append_checks chunk514_checks chunk515_checks)))) (append_checks (append_checks (append_checks chunk516_checks (append_checks chunk517_checks chunk518_checks)) (append_checks chunk519_checks (append_checks chunk520_checks chunk521_checks))) (append_checks (append_checks chunk522_checks (append_checks chunk523_checks chunk524_checks)) (append_checks chunk525_checks (append_checks chunk526_checks chunk527_checks)))))

#print axioms part21

end CollatzConjecture.Row314GlobalQRay3Graph
