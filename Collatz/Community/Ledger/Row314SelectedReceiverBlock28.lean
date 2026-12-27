import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock28
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2688 : Good 2688 12 := page (by decide +kernel)
private theorem p2700 : Good 2700 12 := page (by decide +kernel)
private theorem p2712 : Good 2712 12 := page (by decide +kernel)
private theorem p2724 : Good 2724 12 := page (by decide +kernel)
private theorem p2736 : Good 2736 12 := page (by decide +kernel)
private theorem p2748 : Good 2748 12 := page (by decide +kernel)
private theorem p2760 : Good 2760 12 := page (by decide +kernel)
private theorem p2772 : Good 2772 12 := page (by decide +kernel)
theorem complete : Good 2688 96 := (join (join (join p2688 p2700) (join p2712 p2724)) (join (join p2736 p2748) (join p2760 p2772)))
end CollatzConjecture.Row314SelectedReceiverBlock28
