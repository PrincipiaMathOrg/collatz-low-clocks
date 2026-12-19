import Collatz.Community.Ledger.Row314BoardTernaryIssuerTest

namespace CollatzConjecture.Row314BoardTernaryIssuerBlock1
open Row314BoardTernaryIssuerTest
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem range768 : Good 768 96 := page (by decide +kernel)
private theorem range864 : Good 864 96 := page (by decide +kernel)
private theorem range960 : Good 960 96 := page (by decide +kernel)
private theorem range1056 : Good 1056 96 := page (by decide +kernel)
private theorem range1152 : Good 1152 96 := page (by decide +kernel)
private theorem range1248 : Good 1248 96 := page (by decide +kernel)
private theorem range1344 : Good 1344 96 := page (by decide +kernel)
private theorem range1440 : Good 1440 96 := page (by decide +kernel)

theorem complete : Good 768 768 := (join (join (join range768 range864) (join range960 range1056)) (join (join range1152 range1248) (join range1344 range1440)))
end CollatzConjecture.Row314BoardTernaryIssuerBlock1
