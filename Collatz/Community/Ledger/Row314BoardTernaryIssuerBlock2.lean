import Collatz.Community.Ledger.Row314BoardTernaryIssuerTest

namespace CollatzConjecture.Row314BoardTernaryIssuerBlock2
open Row314BoardTernaryIssuerTest
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem range1536 : Good 1536 96 := page (by decide +kernel)
private theorem range1632 : Good 1632 96 := page (by decide +kernel)
private theorem range1728 : Good 1728 96 := page (by decide +kernel)
private theorem range1824 : Good 1824 96 := page (by decide +kernel)
private theorem range1920 : Good 1920 96 := page (by decide +kernel)
private theorem range2016 : Good 2016 96 := page (by decide +kernel)
private theorem range2112 : Good 2112 96 := page (by decide +kernel)
private theorem range2208 : Good 2208 96 := page (by decide +kernel)

theorem complete : Good 1536 768 := (join (join (join range1536 range1632) (join range1728 range1824)) (join (join range1920 range2016) (join range2112 range2208)))
end CollatzConjecture.Row314BoardTernaryIssuerBlock2
