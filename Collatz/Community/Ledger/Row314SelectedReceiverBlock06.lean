import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock06
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p576 : Good 576 12 := page (by decide +kernel)
private theorem p588 : Good 588 12 := page (by decide +kernel)
private theorem p600 : Good 600 12 := page (by decide +kernel)
private theorem p612 : Good 612 12 := page (by decide +kernel)
private theorem p624 : Good 624 12 := page (by decide +kernel)
private theorem p636 : Good 636 12 := page (by decide +kernel)
private theorem p648 : Good 648 12 := page (by decide +kernel)
private theorem p660 : Good 660 12 := page (by decide +kernel)
theorem complete : Good 576 96 := (join (join (join p576 p588) (join p600 p612)) (join (join p624 p636) (join p648 p660)))
end CollatzConjecture.Row314SelectedReceiverBlock06
