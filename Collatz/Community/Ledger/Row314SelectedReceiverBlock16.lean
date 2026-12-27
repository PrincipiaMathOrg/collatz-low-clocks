import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock16
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1536 : Good 1536 12 := page (by decide +kernel)
private theorem p1548 : Good 1548 12 := page (by decide +kernel)
private theorem p1560 : Good 1560 12 := page (by decide +kernel)
private theorem p1572 : Good 1572 12 := page (by decide +kernel)
private theorem p1584 : Good 1584 12 := page (by decide +kernel)
private theorem p1596 : Good 1596 12 := page (by decide +kernel)
private theorem p1608 : Good 1608 12 := page (by decide +kernel)
private theorem p1620 : Good 1620 12 := page (by decide +kernel)
theorem complete : Good 1536 96 := (join (join (join p1536 p1548) (join p1560 p1572)) (join (join p1584 p1596) (join p1608 p1620)))
end CollatzConjecture.Row314SelectedReceiverBlock16
