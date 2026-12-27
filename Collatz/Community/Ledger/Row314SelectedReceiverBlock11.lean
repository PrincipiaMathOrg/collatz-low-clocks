import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock11
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1056 : Good 1056 12 := page (by decide +kernel)
private theorem p1068 : Good 1068 12 := page (by decide +kernel)
private theorem p1080 : Good 1080 12 := page (by decide +kernel)
private theorem p1092 : Good 1092 12 := page (by decide +kernel)
private theorem p1104 : Good 1104 12 := page (by decide +kernel)
private theorem p1116 : Good 1116 12 := page (by decide +kernel)
private theorem p1128 : Good 1128 12 := page (by decide +kernel)
private theorem p1140 : Good 1140 12 := page (by decide +kernel)
theorem complete : Good 1056 96 := (join (join (join p1056 p1068) (join p1080 p1092)) (join (join p1104 p1116) (join p1128 p1140)))
end CollatzConjecture.Row314SelectedReceiverBlock11
