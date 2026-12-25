import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock45
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4320 : Good 4320 12 := page (by decide +kernel)
private theorem p4332 : Good 4332 12 := page (by decide +kernel)
private theorem p4344 : Good 4344 12 := page (by decide +kernel)
private theorem p4356 : Good 4356 12 := page (by decide +kernel)
private theorem p4368 : Good 4368 12 := page (by decide +kernel)
private theorem p4380 : Good 4380 12 := page (by decide +kernel)
private theorem p4392 : Good 4392 12 := page (by decide +kernel)
private theorem p4404 : Good 4404 12 := page (by decide +kernel)
theorem complete : Good 4320 96 := (join (join (join p4320 p4332) (join p4344 p4356)) (join (join p4368 p4380) (join p4392 p4404)))
end CollatzConjecture.Row314SelectedReceiverBlock45
