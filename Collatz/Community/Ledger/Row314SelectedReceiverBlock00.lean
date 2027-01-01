import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock00
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p0 : Good 0 12 := page (by decide +kernel)
private theorem p12 : Good 12 12 := page (by decide +kernel)
private theorem p24 : Good 24 12 := page (by decide +kernel)
private theorem p36 : Good 36 12 := page (by decide +kernel)
private theorem p48 : Good 48 12 := page (by decide +kernel)
private theorem p60 : Good 60 12 := page (by decide +kernel)
private theorem p72 : Good 72 12 := page (by decide +kernel)
private theorem p84 : Good 84 12 := page (by decide +kernel)
theorem complete : Good 0 96 := (join (join (join p0 p12) (join p24 p36)) (join (join p48 p60) (join p72 p84)))
end CollatzConjecture.Row314SelectedReceiverBlock00
