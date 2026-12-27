import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock50
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4800 : Good 4800 12 := page (by decide +kernel)
private theorem p4812 : Good 4812 12 := page (by decide +kernel)
private theorem p4824 : Good 4824 12 := page (by decide +kernel)
private theorem p4836 : Good 4836 12 := page (by decide +kernel)
private theorem p4848 : Good 4848 12 := page (by decide +kernel)
private theorem p4860 : Good 4860 5 := page (by decide +kernel)
theorem complete : Good 4800 65 := (join (join p4800 (join p4812 p4824)) (join p4836 (join p4848 p4860)))
end CollatzConjecture.Row314SelectedReceiverBlock50
