import Collatz.Community.Ledger.Row314BoardTernaryIssuerTest

namespace CollatzConjecture.Row314BoardTernaryIssuerBlock3
open Row314BoardTernaryIssuerTest
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem range2304 : Good 2304 96 := page (by decide +kernel)
private theorem range2400 : Good 2400 96 := page (by decide +kernel)
private theorem range2496 : Good 2496 96 := page (by decide +kernel)
private theorem range2592 : Good 2592 96 := page (by decide +kernel)
private theorem range2688 : Good 2688 96 := page (by decide +kernel)
private theorem range2784 : Good 2784 96 := page (by decide +kernel)
private theorem range2880 : Good 2880 96 := page (by decide +kernel)
private theorem range2976 : Good 2976 96 := page (by decide +kernel)

theorem complete : Good 2304 768 := (join (join (join range2304 range2400) (join range2496 range2592)) (join (join range2688 range2784) (join range2880 range2976)))
end CollatzConjecture.Row314BoardTernaryIssuerBlock3
