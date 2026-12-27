import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock12
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1152 : Good 1152 12 := page (by decide +kernel)
private theorem p1164 : Good 1164 12 := page (by decide +kernel)
private theorem p1176 : Good 1176 12 := page (by decide +kernel)
private theorem p1188 : Good 1188 12 := page (by decide +kernel)
private theorem p1200 : Good 1200 12 := page (by decide +kernel)
private theorem p1212 : Good 1212 12 := page (by decide +kernel)
private theorem p1224 : Good 1224 12 := page (by decide +kernel)
private theorem p1236 : Good 1236 12 := page (by decide +kernel)
theorem complete : Good 1152 96 := (join (join (join p1152 p1164) (join p1176 p1188)) (join (join p1200 p1212) (join p1224 p1236)))
end CollatzConjecture.Row314SelectedReceiverBlock12
