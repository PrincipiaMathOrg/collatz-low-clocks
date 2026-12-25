import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock05
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p480 : Good 480 12 := page (by decide +kernel)
private theorem p492 : Good 492 12 := page (by decide +kernel)
private theorem p504 : Good 504 12 := page (by decide +kernel)
private theorem p516 : Good 516 12 := page (by decide +kernel)
private theorem p528 : Good 528 12 := page (by decide +kernel)
private theorem p540 : Good 540 12 := page (by decide +kernel)
private theorem p552 : Good 552 12 := page (by decide +kernel)
private theorem p564 : Good 564 12 := page (by decide +kernel)
theorem complete : Good 480 96 := (join (join (join p480 p492) (join p504 p516)) (join (join p528 p540) (join p552 p564)))
end CollatzConjecture.Row314SelectedReceiverBlock05
