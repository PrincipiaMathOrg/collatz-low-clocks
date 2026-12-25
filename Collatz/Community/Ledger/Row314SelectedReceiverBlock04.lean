import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock04
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p384 : Good 384 12 := page (by decide +kernel)
private theorem p396 : Good 396 12 := page (by decide +kernel)
private theorem p408 : Good 408 12 := page (by decide +kernel)
private theorem p420 : Good 420 12 := page (by decide +kernel)
private theorem p432 : Good 432 12 := page (by decide +kernel)
private theorem p444 : Good 444 12 := page (by decide +kernel)
private theorem p456 : Good 456 12 := page (by decide +kernel)
private theorem p468 : Good 468 12 := page (by decide +kernel)
theorem complete : Good 384 96 := (join (join (join p384 p396) (join p408 p420)) (join (join p432 p444) (join p456 p468)))
end CollatzConjecture.Row314SelectedReceiverBlock04
