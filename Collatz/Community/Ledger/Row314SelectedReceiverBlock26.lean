import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock26
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2496 : Good 2496 12 := page (by decide +kernel)
private theorem p2508 : Good 2508 12 := page (by decide +kernel)
private theorem p2520 : Good 2520 12 := page (by decide +kernel)
private theorem p2532 : Good 2532 12 := page (by decide +kernel)
private theorem p2544 : Good 2544 12 := page (by decide +kernel)
private theorem p2556 : Good 2556 12 := page (by decide +kernel)
private theorem p2568 : Good 2568 12 := page (by decide +kernel)
private theorem p2580 : Good 2580 12 := page (by decide +kernel)
theorem complete : Good 2496 96 := (join (join (join p2496 p2508) (join p2520 p2532)) (join (join p2544 p2556) (join p2568 p2580)))
end CollatzConjecture.Row314SelectedReceiverBlock26
