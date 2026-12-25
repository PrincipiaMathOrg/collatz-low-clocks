import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock25
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2400 : Good 2400 12 := page (by decide +kernel)
private theorem p2412 : Good 2412 12 := page (by decide +kernel)
private theorem p2424 : Good 2424 12 := page (by decide +kernel)
private theorem p2436 : Good 2436 12 := page (by decide +kernel)
private theorem p2448 : Good 2448 12 := page (by decide +kernel)
private theorem p2460 : Good 2460 12 := page (by decide +kernel)
private theorem p2472 : Good 2472 12 := page (by decide +kernel)
private theorem p2484 : Good 2484 12 := page (by decide +kernel)
theorem complete : Good 2400 96 := (join (join (join p2400 p2412) (join p2424 p2436)) (join (join p2448 p2460) (join p2472 p2484)))
end CollatzConjecture.Row314SelectedReceiverBlock25
