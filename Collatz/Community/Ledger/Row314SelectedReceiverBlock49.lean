import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock49
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p4704 : Good 4704 12 := page (by decide +kernel)
private theorem p4716 : Good 4716 12 := page (by decide +kernel)
private theorem p4728 : Good 4728 12 := page (by decide +kernel)
private theorem p4740 : Good 4740 12 := page (by decide +kernel)
private theorem p4752 : Good 4752 12 := page (by decide +kernel)
private theorem p4764 : Good 4764 12 := page (by decide +kernel)
private theorem p4776 : Good 4776 12 := page (by decide +kernel)
private theorem p4788 : Good 4788 12 := page (by decide +kernel)
theorem complete : Good 4704 96 := (join (join (join p4704 p4716) (join p4728 p4740)) (join (join p4752 p4764) (join p4776 p4788)))
end CollatzConjecture.Row314SelectedReceiverBlock49
