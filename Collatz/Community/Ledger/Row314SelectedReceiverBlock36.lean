import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock36
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3456 : Good 3456 12 := page (by decide +kernel)
private theorem p3468 : Good 3468 12 := page (by decide +kernel)
private theorem p3480 : Good 3480 12 := page (by decide +kernel)
private theorem p3492 : Good 3492 12 := page (by decide +kernel)
private theorem p3504 : Good 3504 12 := page (by decide +kernel)
private theorem p3516 : Good 3516 12 := page (by decide +kernel)
private theorem p3528 : Good 3528 12 := page (by decide +kernel)
private theorem p3540 : Good 3540 12 := page (by decide +kernel)
theorem complete : Good 3456 96 := (join (join (join p3456 p3468) (join p3480 p3492)) (join (join p3504 p3516) (join p3528 p3540)))
end CollatzConjecture.Row314SelectedReceiverBlock36
