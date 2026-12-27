import Collatz.Community.Ledger.Row314BoardAxisIssuerTest

namespace CollatzConjecture.Row314BoardAxisIssuerBlock2
open Row314BoardAxisIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem range3264 : Good 3264 96 := page (by decide +kernel)
private theorem range3360 : Good 3360 96 := page (by decide +kernel)
private theorem range3456 : Good 3456 96 := page (by decide +kernel)
private theorem range3552 : Good 3552 96 := page (by decide +kernel)
private theorem range3648 : Good 3648 96 := page (by decide +kernel)
private theorem range3744 : Good 3744 96 := page (by decide +kernel)
private theorem range3840 : Good 3840 96 := page (by decide +kernel)
private theorem range3936 : Good 3936 96 := page (by decide +kernel)
private theorem range4032 : Good 4032 96 := page (by decide +kernel)
private theorem range4128 : Good 4128 96 := page (by decide +kernel)
private theorem range4224 : Good 4224 96 := page (by decide +kernel)
private theorem range4320 : Good 4320 96 := page (by decide +kernel)
private theorem range4416 : Good 4416 96 := page (by decide +kernel)
private theorem range4512 : Good 4512 96 := page (by decide +kernel)
private theorem range4608 : Good 4608 96 := page (by decide +kernel)
private theorem range4704 : Good 4704 96 := page (by decide +kernel)
private theorem range4800 : Good 4800 65 := page (by decide +kernel)

theorem complete : Good 3264 1601 :=
  (join (join (join (join range3264 range3360) (join range3456 range3552)) (join (join range3648 range3744) (join range3840 range3936))) (join (join (join range4032 range4128) (join range4224 range4320)) (join (join range4416 range4512) (join range4608 (join range4704 range4800)))))
end CollatzConjecture.Row314BoardAxisIssuerBlock2
