import Collatz.Community.Ledger.Row314BoardTernaryIssuerTest

namespace CollatzConjecture.Row314BoardTernaryIssuerBlock0
open Row314BoardTernaryIssuerTest
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem range0 : Good 0 96 := page (by decide +kernel)
private theorem range96 : Good 96 96 := page (by decide +kernel)
private theorem range192 : Good 192 96 := page (by decide +kernel)
private theorem range288 : Good 288 96 := page (by decide +kernel)
private theorem range384 : Good 384 96 := page (by decide +kernel)
private theorem range480 : Good 480 96 := page (by decide +kernel)
private theorem range576 : Good 576 96 := page (by decide +kernel)
private theorem range672 : Good 672 96 := page (by decide +kernel)

theorem complete : Good 0 768 := (join (join (join range0 range96) (join range192 range288)) (join (join range384 range480) (join range576 range672)))
end CollatzConjecture.Row314BoardTernaryIssuerBlock0
