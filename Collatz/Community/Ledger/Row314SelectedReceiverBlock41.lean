import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock41
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p3936 : Good 3936 12 := page (by decide +kernel)
private theorem p3948 : Good 3948 12 := page (by decide +kernel)
private theorem p3960 : Good 3960 12 := page (by decide +kernel)
private theorem p3972 : Good 3972 12 := page (by decide +kernel)
private theorem p3984 : Good 3984 12 := page (by decide +kernel)
private theorem p3996 : Good 3996 12 := page (by decide +kernel)
private theorem p4008 : Good 4008 12 := page (by decide +kernel)
private theorem p4020 : Good 4020 12 := page (by decide +kernel)
theorem complete : Good 3936 96 := (join (join (join p3936 p3948) (join p3960 p3972)) (join (join p3984 p3996) (join p4008 p4020)))
end CollatzConjecture.Row314SelectedReceiverBlock41
