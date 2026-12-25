import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock39
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3744 : Good 3744 12 := page (by decide +kernel)
private theorem p3756 : Good 3756 12 := page (by decide +kernel)
private theorem p3768 : Good 3768 12 := page (by decide +kernel)
private theorem p3780 : Good 3780 12 := page (by decide +kernel)
private theorem p3792 : Good 3792 12 := page (by decide +kernel)
private theorem p3804 : Good 3804 12 := page (by decide +kernel)
private theorem p3816 : Good 3816 12 := page (by decide +kernel)
private theorem p3828 : Good 3828 12 := page (by decide +kernel)
theorem complete : Good 3744 96 := (join (join (join p3744 p3756) (join p3768 p3780)) (join (join p3792 p3804) (join p3816 p3828)))
end CollatzConjecture.Row314SelectedReceiverBlock39
