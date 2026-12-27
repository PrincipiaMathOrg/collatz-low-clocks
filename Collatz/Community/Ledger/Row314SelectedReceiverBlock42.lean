import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock42
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4032 : Good 4032 12 := page (by decide +kernel)
private theorem p4044 : Good 4044 12 := page (by decide +kernel)
private theorem p4056 : Good 4056 12 := page (by decide +kernel)
private theorem p4068 : Good 4068 12 := page (by decide +kernel)
private theorem p4080 : Good 4080 12 := page (by decide +kernel)
private theorem p4092 : Good 4092 12 := page (by decide +kernel)
private theorem p4104 : Good 4104 12 := page (by decide +kernel)
private theorem p4116 : Good 4116 12 := page (by decide +kernel)
theorem complete : Good 4032 96 := (join (join (join p4032 p4044) (join p4056 p4068)) (join (join p4080 p4092) (join p4104 p4116)))
end CollatzConjecture.Row314SelectedReceiverBlock42
