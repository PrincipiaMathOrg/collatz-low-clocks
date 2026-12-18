import Collatz.Community.Ledger.Row314BoardTernaryIssuerTest

namespace CollatzConjecture.Row314BoardTernaryIssuerBlock6
open Row314BoardTernaryIssuerTest
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem range4608 : Good 4608 96 := page (by decide +kernel)
private theorem range4704 : Good 4704 96 := page (by decide +kernel)
private theorem range4800 : Good 4800 65 := page (by decide +kernel)

theorem complete : Good 4608 257 := (join range4608 (join range4704 range4800))
end CollatzConjecture.Row314BoardTernaryIssuerBlock6
