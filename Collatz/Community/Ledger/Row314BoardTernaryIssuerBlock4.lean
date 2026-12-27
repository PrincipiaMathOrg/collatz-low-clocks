import Collatz.Community.Ledger.Row314BoardTernaryIssuerTest

namespace CollatzConjecture.Row314BoardTernaryIssuerBlock4
open Row314BoardTernaryIssuerTest
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem range3072 : Good 3072 96 := page (by decide +kernel)
private theorem range3168 : Good 3168 96 := page (by decide +kernel)
private theorem range3264 : Good 3264 96 := page (by decide +kernel)
private theorem range3360 : Good 3360 96 := page (by decide +kernel)
private theorem range3456 : Good 3456 96 := page (by decide +kernel)
private theorem range3552 : Good 3552 96 := page (by decide +kernel)
private theorem range3648 : Good 3648 96 := page (by decide +kernel)
private theorem range3744 : Good 3744 96 := page (by decide +kernel)

theorem complete : Good 3072 768 := (join (join (join range3072 range3168) (join range3264 range3360)) (join (join range3456 range3552) (join range3648 range3744)))
end CollatzConjecture.Row314BoardTernaryIssuerBlock4
