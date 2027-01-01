import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock38
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3648 : Good 3648 12 := page (by decide +kernel)
private theorem p3660 : Good 3660 12 := page (by decide +kernel)
private theorem p3672 : Good 3672 12 := page (by decide +kernel)
private theorem p3684 : Good 3684 12 := page (by decide +kernel)
private theorem p3696 : Good 3696 12 := page (by decide +kernel)
private theorem p3708 : Good 3708 12 := page (by decide +kernel)
private theorem p3720 : Good 3720 12 := page (by decide +kernel)
private theorem p3732 : Good 3732 12 := page (by decide +kernel)
theorem complete : Good 3648 96 := (join (join (join p3648 p3660) (join p3672 p3684)) (join (join p3696 p3708) (join p3720 p3732)))
end CollatzConjecture.Row314SelectedReceiverBlock38
