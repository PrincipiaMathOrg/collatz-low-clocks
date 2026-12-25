import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock48
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4608 : Good 4608 12 := page (by decide +kernel)
private theorem p4620 : Good 4620 12 := page (by decide +kernel)
private theorem p4632 : Good 4632 12 := page (by decide +kernel)
private theorem p4644 : Good 4644 12 := page (by decide +kernel)
private theorem p4656 : Good 4656 12 := page (by decide +kernel)
private theorem p4668 : Good 4668 12 := page (by decide +kernel)
private theorem p4680 : Good 4680 12 := page (by decide +kernel)
private theorem p4692 : Good 4692 12 := page (by decide +kernel)
theorem complete : Good 4608 96 := (join (join (join p4608 p4620) (join p4632 p4644)) (join (join p4656 p4668) (join p4680 p4692)))
end CollatzConjecture.Row314SelectedReceiverBlock48
