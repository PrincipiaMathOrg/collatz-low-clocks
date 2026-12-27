import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock35
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3360 : Good 3360 12 := page (by decide +kernel)
private theorem p3372 : Good 3372 12 := page (by decide +kernel)
private theorem p3384 : Good 3384 12 := page (by decide +kernel)
private theorem p3396 : Good 3396 12 := page (by decide +kernel)
private theorem p3408 : Good 3408 12 := page (by decide +kernel)
private theorem p3420 : Good 3420 12 := page (by decide +kernel)
private theorem p3432 : Good 3432 12 := page (by decide +kernel)
private theorem p3444 : Good 3444 12 := page (by decide +kernel)
theorem complete : Good 3360 96 := (join (join (join p3360 p3372) (join p3384 p3396)) (join (join p3408 p3420) (join p3432 p3444)))
end CollatzConjecture.Row314SelectedReceiverBlock35
