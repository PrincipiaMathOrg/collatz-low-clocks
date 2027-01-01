import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock23
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2208 : Good 2208 12 := page (by decide +kernel)
private theorem p2220 : Good 2220 12 := page (by decide +kernel)
private theorem p2232 : Good 2232 12 := page (by decide +kernel)
private theorem p2244 : Good 2244 12 := page (by decide +kernel)
private theorem p2256 : Good 2256 12 := page (by decide +kernel)
private theorem p2268 : Good 2268 12 := page (by decide +kernel)
private theorem p2280 : Good 2280 12 := page (by decide +kernel)
private theorem p2292 : Good 2292 12 := page (by decide +kernel)
theorem complete : Good 2208 96 := (join (join (join p2208 p2220) (join p2232 p2244)) (join (join p2256 p2268) (join p2280 p2292)))
end CollatzConjecture.Row314SelectedReceiverBlock23
