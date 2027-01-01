import Collatz.Community.Ledger.Row314BoardTernaryIssuerTest

namespace CollatzConjecture.Row314BoardTernaryIssuerBlock5
open Row314BoardTernaryIssuerTest
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem range3840 : Good 3840 96 := page (by decide +kernel)
private theorem range3936 : Good 3936 96 := page (by decide +kernel)
private theorem range4032 : Good 4032 96 := page (by decide +kernel)
private theorem range4128 : Good 4128 96 := page (by decide +kernel)
private theorem range4224 : Good 4224 96 := page (by decide +kernel)
private theorem range4320 : Good 4320 96 := page (by decide +kernel)
private theorem range4416 : Good 4416 96 := page (by decide +kernel)
private theorem range4512 : Good 4512 96 := page (by decide +kernel)

theorem complete : Good 3840 768 := (join (join (join range3840 range3936) (join range4032 range4128)) (join (join range4224 range4320) (join range4416 range4512)))
end CollatzConjecture.Row314BoardTernaryIssuerBlock5
