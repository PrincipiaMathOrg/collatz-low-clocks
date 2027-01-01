import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock22
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2112 : Good 2112 12 := page (by decide +kernel)
private theorem p2124 : Good 2124 12 := page (by decide +kernel)
private theorem p2136 : Good 2136 12 := page (by decide +kernel)
private theorem p2148 : Good 2148 12 := page (by decide +kernel)
private theorem p2160 : Good 2160 12 := page (by decide +kernel)
private theorem p2172 : Good 2172 12 := page (by decide +kernel)
private theorem p2184 : Good 2184 12 := page (by decide +kernel)
private theorem p2196 : Good 2196 12 := page (by decide +kernel)
theorem complete : Good 2112 96 := (join (join (join p2112 p2124) (join p2136 p2148)) (join (join p2160 p2172) (join p2184 p2196)))
end CollatzConjecture.Row314SelectedReceiverBlock22
