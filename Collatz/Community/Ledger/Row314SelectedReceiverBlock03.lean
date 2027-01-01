import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock03
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p288 : Good 288 12 := page (by decide +kernel)
private theorem p300 : Good 300 12 := page (by decide +kernel)
private theorem p312 : Good 312 12 := page (by decide +kernel)
private theorem p324 : Good 324 12 := page (by decide +kernel)
private theorem p336 : Good 336 12 := page (by decide +kernel)
private theorem p348 : Good 348 12 := page (by decide +kernel)
private theorem p360 : Good 360 12 := page (by decide +kernel)
private theorem p372 : Good 372 12 := page (by decide +kernel)
theorem complete : Good 288 96 := (join (join (join p288 p300) (join p312 p324)) (join (join p336 p348) (join p360 p372)))
end CollatzConjecture.Row314SelectedReceiverBlock03
