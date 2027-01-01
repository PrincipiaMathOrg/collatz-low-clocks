import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock08
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p768 : Good 768 12 := page (by decide +kernel)
private theorem p780 : Good 780 12 := page (by decide +kernel)
private theorem p792 : Good 792 12 := page (by decide +kernel)
private theorem p804 : Good 804 12 := page (by decide +kernel)
private theorem p816 : Good 816 12 := page (by decide +kernel)
private theorem p828 : Good 828 12 := page (by decide +kernel)
private theorem p840 : Good 840 12 := page (by decide +kernel)
private theorem p852 : Good 852 12 := page (by decide +kernel)
theorem complete : Good 768 96 := (join (join (join p768 p780) (join p792 p804)) (join (join p816 p828) (join p840 p852)))
end CollatzConjecture.Row314SelectedReceiverBlock08
