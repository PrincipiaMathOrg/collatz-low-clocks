import Collatz.Community.Ledger.Row314BoardAxisIssuerTest

namespace CollatzConjecture.Row314BoardAxisIssuerBlock0
open Row314BoardAxisIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem range0 : Good 0 96 := page (by decide +kernel)
private theorem range96 : Good 96 96 := page (by decide +kernel)
private theorem range192 : Good 192 96 := page (by decide +kernel)
private theorem range288 : Good 288 96 := page (by decide +kernel)
private theorem range384 : Good 384 96 := page (by decide +kernel)
private theorem range480 : Good 480 96 := page (by decide +kernel)
private theorem range576 : Good 576 96 := page (by decide +kernel)
private theorem range672 : Good 672 96 := page (by decide +kernel)
private theorem range768 : Good 768 96 := page (by decide +kernel)
private theorem range864 : Good 864 96 := page (by decide +kernel)
private theorem range960 : Good 960 96 := page (by decide +kernel)
private theorem range1056 : Good 1056 96 := page (by decide +kernel)
private theorem range1152 : Good 1152 96 := page (by decide +kernel)
private theorem range1248 : Good 1248 96 := page (by decide +kernel)
private theorem range1344 : Good 1344 96 := page (by decide +kernel)
private theorem range1440 : Good 1440 96 := page (by decide +kernel)
private theorem range1536 : Good 1536 96 := page (by decide +kernel)

theorem complete : Good 0 1632 :=
  (join (join (join (join range0 range96) (join range192 range288)) (join (join range384 range480) (join range576 range672))) (join (join (join range768 range864) (join range960 range1056)) (join (join range1152 range1248) (join range1344 (join range1440 range1536)))))
end CollatzConjecture.Row314BoardAxisIssuerBlock0
