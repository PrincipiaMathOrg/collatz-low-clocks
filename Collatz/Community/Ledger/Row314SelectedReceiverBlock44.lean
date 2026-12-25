import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock44
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4224 : Good 4224 12 := page (by decide +kernel)
private theorem p4236 : Good 4236 12 := page (by decide +kernel)
private theorem p4248 : Good 4248 12 := page (by decide +kernel)
private theorem p4260 : Good 4260 12 := page (by decide +kernel)
private theorem p4272 : Good 4272 12 := page (by decide +kernel)
private theorem p4284 : Good 4284 12 := page (by decide +kernel)
private theorem p4296 : Good 4296 12 := page (by decide +kernel)
private theorem p4308 : Good 4308 12 := page (by decide +kernel)
theorem complete : Good 4224 96 := (join (join (join p4224 p4236) (join p4248 p4260)) (join (join p4272 p4284) (join p4296 p4308)))
end CollatzConjecture.Row314SelectedReceiverBlock44
