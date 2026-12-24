import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock32
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3072 : Good 3072 12 := page (by decide +kernel)
private theorem p3084 : Good 3084 12 := page (by decide +kernel)
private theorem p3096 : Good 3096 12 := page (by decide +kernel)
private theorem p3108 : Good 3108 12 := page (by decide +kernel)
private theorem p3120 : Good 3120 12 := page (by decide +kernel)
private theorem p3132 : Good 3132 12 := page (by decide +kernel)
private theorem p3144 : Good 3144 12 := page (by decide +kernel)
private theorem p3156 : Good 3156 12 := page (by decide +kernel)
theorem complete : Good 3072 96 := (join (join (join p3072 p3084) (join p3096 p3108)) (join (join p3120 p3132) (join p3144 p3156)))
end CollatzConjecture.Row314SelectedReceiverBlock32
