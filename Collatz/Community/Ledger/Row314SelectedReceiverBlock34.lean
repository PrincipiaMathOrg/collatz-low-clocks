import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock34
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3264 : Good 3264 12 := page (by decide +kernel)
private theorem p3276 : Good 3276 12 := page (by decide +kernel)
private theorem p3288 : Good 3288 12 := page (by decide +kernel)
private theorem p3300 : Good 3300 12 := page (by decide +kernel)
private theorem p3312 : Good 3312 12 := page (by decide +kernel)
private theorem p3324 : Good 3324 12 := page (by decide +kernel)
private theorem p3336 : Good 3336 12 := page (by decide +kernel)
private theorem p3348 : Good 3348 12 := page (by decide +kernel)
theorem complete : Good 3264 96 := (join (join (join p3264 p3276) (join p3288 p3300)) (join (join p3312 p3324) (join p3336 p3348)))
end CollatzConjecture.Row314SelectedReceiverBlock34
