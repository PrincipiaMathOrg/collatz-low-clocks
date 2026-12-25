import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock27
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2592 : Good 2592 12 := page (by decide +kernel)
private theorem p2604 : Good 2604 12 := page (by decide +kernel)
private theorem p2616 : Good 2616 12 := page (by decide +kernel)
private theorem p2628 : Good 2628 12 := page (by decide +kernel)
private theorem p2640 : Good 2640 12 := page (by decide +kernel)
private theorem p2652 : Good 2652 12 := page (by decide +kernel)
private theorem p2664 : Good 2664 12 := page (by decide +kernel)
private theorem p2676 : Good 2676 12 := page (by decide +kernel)
theorem complete : Good 2592 96 := (join (join (join p2592 p2604) (join p2616 p2628)) (join (join p2640 p2652) (join p2664 p2676)))
end CollatzConjecture.Row314SelectedReceiverBlock27
