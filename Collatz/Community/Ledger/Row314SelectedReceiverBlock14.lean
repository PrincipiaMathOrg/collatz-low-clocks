import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock14
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1344 : Good 1344 12 := page (by decide +kernel)
private theorem p1356 : Good 1356 12 := page (by decide +kernel)
private theorem p1368 : Good 1368 12 := page (by decide +kernel)
private theorem p1380 : Good 1380 12 := page (by decide +kernel)
private theorem p1392 : Good 1392 12 := page (by decide +kernel)
private theorem p1404 : Good 1404 12 := page (by decide +kernel)
private theorem p1416 : Good 1416 12 := page (by decide +kernel)
private theorem p1428 : Good 1428 12 := page (by decide +kernel)
theorem complete : Good 1344 96 := (join (join (join p1344 p1356) (join p1368 p1380)) (join (join p1392 p1404) (join p1416 p1428)))
end CollatzConjecture.Row314SelectedReceiverBlock14
