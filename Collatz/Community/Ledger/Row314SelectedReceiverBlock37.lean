import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock37
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3552 : Good 3552 12 := page (by decide +kernel)
private theorem p3564 : Good 3564 12 := page (by decide +kernel)
private theorem p3576 : Good 3576 12 := page (by decide +kernel)
private theorem p3588 : Good 3588 12 := page (by decide +kernel)
private theorem p3600 : Good 3600 12 := page (by decide +kernel)
private theorem p3612 : Good 3612 12 := page (by decide +kernel)
private theorem p3624 : Good 3624 12 := page (by decide +kernel)
private theorem p3636 : Good 3636 12 := page (by decide +kernel)
theorem complete : Good 3552 96 := (join (join (join p3552 p3564) (join p3576 p3588)) (join (join p3600 p3612) (join p3624 p3636)))
end CollatzConjecture.Row314SelectedReceiverBlock37
