import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock46
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4416 : Good 4416 12 := page (by decide +kernel)
private theorem p4428 : Good 4428 12 := page (by decide +kernel)
private theorem p4440 : Good 4440 12 := page (by decide +kernel)
private theorem p4452 : Good 4452 12 := page (by decide +kernel)
private theorem p4464 : Good 4464 12 := page (by decide +kernel)
private theorem p4476 : Good 4476 12 := page (by decide +kernel)
private theorem p4488 : Good 4488 12 := page (by decide +kernel)
private theorem p4500 : Good 4500 12 := page (by decide +kernel)
theorem complete : Good 4416 96 := (join (join (join p4416 p4428) (join p4440 p4452)) (join (join p4464 p4476) (join p4488 p4500)))
end CollatzConjecture.Row314SelectedReceiverBlock46
