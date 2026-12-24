import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock33
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3168 : Good 3168 12 := page (by decide +kernel)
private theorem p3180 : Good 3180 12 := page (by decide +kernel)
private theorem p3192 : Good 3192 12 := page (by decide +kernel)
private theorem p3204 : Good 3204 12 := page (by decide +kernel)
private theorem p3216 : Good 3216 12 := page (by decide +kernel)
private theorem p3228 : Good 3228 12 := page (by decide +kernel)
private theorem p3240 : Good 3240 12 := page (by decide +kernel)
private theorem p3252 : Good 3252 12 := page (by decide +kernel)
theorem complete : Good 3168 96 := (join (join (join p3168 p3180) (join p3192 p3204)) (join (join p3216 p3228) (join p3240 p3252)))
end CollatzConjecture.Row314SelectedReceiverBlock33
