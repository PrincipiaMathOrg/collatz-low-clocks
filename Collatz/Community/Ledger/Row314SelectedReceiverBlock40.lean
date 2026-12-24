import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock40
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3840 : Good 3840 12 := page (by decide +kernel)
private theorem p3852 : Good 3852 12 := page (by decide +kernel)
private theorem p3864 : Good 3864 12 := page (by decide +kernel)
private theorem p3876 : Good 3876 12 := page (by decide +kernel)
private theorem p3888 : Good 3888 12 := page (by decide +kernel)
private theorem p3900 : Good 3900 12 := page (by decide +kernel)
private theorem p3912 : Good 3912 12 := page (by decide +kernel)
private theorem p3924 : Good 3924 12 := page (by decide +kernel)
theorem complete : Good 3840 96 := (join (join (join p3840 p3852) (join p3864 p3876)) (join (join p3888 p3900) (join p3912 p3924)))
end CollatzConjecture.Row314SelectedReceiverBlock40
