import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock30
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2880 : Good 2880 12 := page (by decide +kernel)
private theorem p2892 : Good 2892 12 := page (by decide +kernel)
private theorem p2904 : Good 2904 12 := page (by decide +kernel)
private theorem p2916 : Good 2916 12 := page (by decide +kernel)
private theorem p2928 : Good 2928 12 := page (by decide +kernel)
private theorem p2940 : Good 2940 12 := page (by decide +kernel)
private theorem p2952 : Good 2952 12 := page (by decide +kernel)
private theorem p2964 : Good 2964 12 := page (by decide +kernel)
theorem complete : Good 2880 96 := (join (join (join p2880 p2892) (join p2904 p2916)) (join (join p2928 p2940) (join p2952 p2964)))
end CollatzConjecture.Row314SelectedReceiverBlock30
