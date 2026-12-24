import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock10
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p960 : Good 960 12 := page (by decide +kernel)
private theorem p972 : Good 972 12 := page (by decide +kernel)
private theorem p984 : Good 984 12 := page (by decide +kernel)
private theorem p996 : Good 996 12 := page (by decide +kernel)
private theorem p1008 : Good 1008 12 := page (by decide +kernel)
private theorem p1020 : Good 1020 12 := page (by decide +kernel)
private theorem p1032 : Good 1032 12 := page (by decide +kernel)
private theorem p1044 : Good 1044 12 := page (by decide +kernel)
theorem complete : Good 960 96 := (join (join (join p960 p972) (join p984 p996)) (join (join p1008 p1020) (join p1032 p1044)))
end CollatzConjecture.Row314SelectedReceiverBlock10
