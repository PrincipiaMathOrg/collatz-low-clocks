import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock17
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1632 : Good 1632 12 := page (by decide +kernel)
private theorem p1644 : Good 1644 12 := page (by decide +kernel)
private theorem p1656 : Good 1656 12 := page (by decide +kernel)
private theorem p1668 : Good 1668 12 := page (by decide +kernel)
private theorem p1680 : Good 1680 12 := page (by decide +kernel)
private theorem p1692 : Good 1692 12 := page (by decide +kernel)
private theorem p1704 : Good 1704 12 := page (by decide +kernel)
private theorem p1716 : Good 1716 12 := page (by decide +kernel)
theorem complete : Good 1632 96 := (join (join (join p1632 p1644) (join p1656 p1668)) (join (join p1680 p1692) (join p1704 p1716)))
end CollatzConjecture.Row314SelectedReceiverBlock17
