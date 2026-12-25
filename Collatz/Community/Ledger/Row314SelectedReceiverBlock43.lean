import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock43
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4128 : Good 4128 12 := page (by decide +kernel)
private theorem p4140 : Good 4140 12 := page (by decide +kernel)
private theorem p4152 : Good 4152 12 := page (by decide +kernel)
private theorem p4164 : Good 4164 12 := page (by decide +kernel)
private theorem p4176 : Good 4176 12 := page (by decide +kernel)
private theorem p4188 : Good 4188 12 := page (by decide +kernel)
private theorem p4200 : Good 4200 12 := page (by decide +kernel)
private theorem p4212 : Good 4212 12 := page (by decide +kernel)
theorem complete : Good 4128 96 := (join (join (join p4128 p4140) (join p4152 p4164)) (join (join p4176 p4188) (join p4200 p4212)))
end CollatzConjecture.Row314SelectedReceiverBlock43
