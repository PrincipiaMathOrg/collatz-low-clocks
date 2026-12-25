import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock21
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2016 : Good 2016 12 := page (by decide +kernel)
private theorem p2028 : Good 2028 12 := page (by decide +kernel)
private theorem p2040 : Good 2040 12 := page (by decide +kernel)
private theorem p2052 : Good 2052 12 := page (by decide +kernel)
private theorem p2064 : Good 2064 12 := page (by decide +kernel)
private theorem p2076 : Good 2076 12 := page (by decide +kernel)
private theorem p2088 : Good 2088 12 := page (by decide +kernel)
private theorem p2100 : Good 2100 12 := page (by decide +kernel)
theorem complete : Good 2016 96 := (join (join (join p2016 p2028) (join p2040 p2052)) (join (join p2064 p2076) (join p2088 p2100)))
end CollatzConjecture.Row314SelectedReceiverBlock21
