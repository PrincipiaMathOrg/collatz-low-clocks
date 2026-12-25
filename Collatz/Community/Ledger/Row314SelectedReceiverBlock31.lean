import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock31
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2976 : Good 2976 12 := page (by decide +kernel)
private theorem p2988 : Good 2988 12 := page (by decide +kernel)
private theorem p3000 : Good 3000 12 := page (by decide +kernel)
private theorem p3012 : Good 3012 12 := page (by decide +kernel)
private theorem p3024 : Good 3024 12 := page (by decide +kernel)
private theorem p3036 : Good 3036 12 := page (by decide +kernel)
private theorem p3048 : Good 3048 12 := page (by decide +kernel)
private theorem p3060 : Good 3060 12 := page (by decide +kernel)
theorem complete : Good 2976 96 := (join (join (join p2976 p2988) (join p3000 p3012)) (join (join p3024 p3036) (join p3048 p3060)))
end CollatzConjecture.Row314SelectedReceiverBlock31
