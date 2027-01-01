import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock13
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1248 : Good 1248 12 := page (by decide +kernel)
private theorem p1260 : Good 1260 12 := page (by decide +kernel)
private theorem p1272 : Good 1272 12 := page (by decide +kernel)
private theorem p1284 : Good 1284 12 := page (by decide +kernel)
private theorem p1296 : Good 1296 12 := page (by decide +kernel)
private theorem p1308 : Good 1308 12 := page (by decide +kernel)
private theorem p1320 : Good 1320 12 := page (by decide +kernel)
private theorem p1332 : Good 1332 12 := page (by decide +kernel)
theorem complete : Good 1248 96 := (join (join (join p1248 p1260) (join p1272 p1284)) (join (join p1296 p1308) (join p1320 p1332)))
end CollatzConjecture.Row314SelectedReceiverBlock13
