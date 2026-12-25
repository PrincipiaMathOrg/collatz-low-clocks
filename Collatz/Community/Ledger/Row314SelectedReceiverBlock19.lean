import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock19
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1824 : Good 1824 12 := page (by decide +kernel)
private theorem p1836 : Good 1836 12 := page (by decide +kernel)
private theorem p1848 : Good 1848 12 := page (by decide +kernel)
private theorem p1860 : Good 1860 12 := page (by decide +kernel)
private theorem p1872 : Good 1872 12 := page (by decide +kernel)
private theorem p1884 : Good 1884 12 := page (by decide +kernel)
private theorem p1896 : Good 1896 12 := page (by decide +kernel)
private theorem p1908 : Good 1908 12 := page (by decide +kernel)
theorem complete : Good 1824 96 := (join (join (join p1824 p1836) (join p1848 p1860)) (join (join p1872 p1884) (join p1896 p1908)))
end CollatzConjecture.Row314SelectedReceiverBlock19
