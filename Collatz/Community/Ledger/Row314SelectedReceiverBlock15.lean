import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock15
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1440 : Good 1440 12 := page (by decide +kernel)
private theorem p1452 : Good 1452 12 := page (by decide +kernel)
private theorem p1464 : Good 1464 12 := page (by decide +kernel)
private theorem p1476 : Good 1476 12 := page (by decide +kernel)
private theorem p1488 : Good 1488 12 := page (by decide +kernel)
private theorem p1500 : Good 1500 12 := page (by decide +kernel)
private theorem p1512 : Good 1512 12 := page (by decide +kernel)
private theorem p1524 : Good 1524 12 := page (by decide +kernel)
theorem complete : Good 1440 96 := (join (join (join p1440 p1452) (join p1464 p1476)) (join (join p1488 p1500) (join p1512 p1524)))
end CollatzConjecture.Row314SelectedReceiverBlock15
