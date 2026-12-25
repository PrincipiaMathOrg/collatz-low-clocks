import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock47
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4512 : Good 4512 12 := page (by decide +kernel)
private theorem p4524 : Good 4524 12 := page (by decide +kernel)
private theorem p4536 : Good 4536 12 := page (by decide +kernel)
private theorem p4548 : Good 4548 12 := page (by decide +kernel)
private theorem p4560 : Good 4560 12 := page (by decide +kernel)
private theorem p4572 : Good 4572 12 := page (by decide +kernel)
private theorem p4584 : Good 4584 12 := page (by decide +kernel)
private theorem p4596 : Good 4596 12 := page (by decide +kernel)
theorem complete : Good 4512 96 := (join (join (join p4512 p4524) (join p4536 p4548)) (join (join p4560 p4572) (join p4584 p4596)))
end CollatzConjecture.Row314SelectedReceiverBlock47
