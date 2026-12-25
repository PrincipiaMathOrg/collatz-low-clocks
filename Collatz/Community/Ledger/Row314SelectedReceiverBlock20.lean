import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock20
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1920 : Good 1920 12 := page (by decide +kernel)
private theorem p1932 : Good 1932 12 := page (by decide +kernel)
private theorem p1944 : Good 1944 12 := page (by decide +kernel)
private theorem p1956 : Good 1956 12 := page (by decide +kernel)
private theorem p1968 : Good 1968 12 := page (by decide +kernel)
private theorem p1980 : Good 1980 12 := page (by decide +kernel)
private theorem p1992 : Good 1992 12 := page (by decide +kernel)
private theorem p2004 : Good 2004 12 := page (by decide +kernel)
theorem complete : Good 1920 96 := (join (join (join p1920 p1932) (join p1944 p1956)) (join (join p1968 p1980) (join p1992 p2004)))
end CollatzConjecture.Row314SelectedReceiverBlock20
