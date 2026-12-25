import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock18
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p1728 : Good 1728 12 := page (by decide +kernel)
private theorem p1740 : Good 1740 12 := page (by decide +kernel)
private theorem p1752 : Good 1752 12 := page (by decide +kernel)
private theorem p1764 : Good 1764 12 := page (by decide +kernel)
private theorem p1776 : Good 1776 12 := page (by decide +kernel)
private theorem p1788 : Good 1788 12 := page (by decide +kernel)
private theorem p1800 : Good 1800 12 := page (by decide +kernel)
private theorem p1812 : Good 1812 12 := page (by decide +kernel)
theorem complete : Good 1728 96 := (join (join (join p1728 p1740) (join p1752 p1764)) (join (join p1776 p1788) (join p1800 p1812)))
end CollatzConjecture.Row314SelectedReceiverBlock18
