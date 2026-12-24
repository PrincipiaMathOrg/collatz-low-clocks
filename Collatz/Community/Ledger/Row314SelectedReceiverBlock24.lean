import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock24
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2304 : Good 2304 12 := page (by decide +kernel)
private theorem p2316 : Good 2316 12 := page (by decide +kernel)
private theorem p2328 : Good 2328 12 := page (by decide +kernel)
private theorem p2340 : Good 2340 12 := page (by decide +kernel)
private theorem p2352 : Good 2352 12 := page (by decide +kernel)
private theorem p2364 : Good 2364 12 := page (by decide +kernel)
private theorem p2376 : Good 2376 12 := page (by decide +kernel)
private theorem p2388 : Good 2388 12 := page (by decide +kernel)
theorem complete : Good 2304 96 := (join (join (join p2304 p2316) (join p2328 p2340)) (join (join p2352 p2364) (join p2376 p2388)))
end CollatzConjecture.Row314SelectedReceiverBlock24
