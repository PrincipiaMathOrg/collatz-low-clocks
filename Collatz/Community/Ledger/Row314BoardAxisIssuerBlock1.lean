import Collatz.Community.Ledger.Row314BoardAxisIssuerTest

namespace CollatzConjecture.Row314BoardAxisIssuerBlock1
open Row314BoardAxisIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem range1632 : Good 1632 96 := page (by decide +kernel)
private theorem range1728 : Good 1728 96 := page (by decide +kernel)
private theorem range1824 : Good 1824 96 := page (by decide +kernel)
private theorem range1920 : Good 1920 96 := page (by decide +kernel)
private theorem range2016 : Good 2016 96 := page (by decide +kernel)
private theorem range2112 : Good 2112 96 := page (by decide +kernel)
private theorem range2208 : Good 2208 96 := page (by decide +kernel)
private theorem range2304 : Good 2304 96 := page (by decide +kernel)
private theorem range2400 : Good 2400 96 := page (by decide +kernel)
private theorem range2496 : Good 2496 96 := page (by decide +kernel)
private theorem range2592 : Good 2592 96 := page (by decide +kernel)
private theorem range2688 : Good 2688 96 := page (by decide +kernel)
private theorem range2784 : Good 2784 96 := page (by decide +kernel)
private theorem range2880 : Good 2880 96 := page (by decide +kernel)
private theorem range2976 : Good 2976 96 := page (by decide +kernel)
private theorem range3072 : Good 3072 96 := page (by decide +kernel)
private theorem range3168 : Good 3168 96 := page (by decide +kernel)

theorem complete : Good 1632 1632 :=
  (join (join (join (join range1632 range1728) (join range1824 range1920)) (join (join range2016 range2112) (join range2208 range2304))) (join (join (join range2400 range2496) (join range2592 range2688)) (join (join range2784 range2880) (join range2976 (join range3072 range3168)))))
end CollatzConjecture.Row314BoardAxisIssuerBlock1
