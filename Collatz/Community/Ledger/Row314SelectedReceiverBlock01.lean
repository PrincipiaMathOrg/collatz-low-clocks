import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock01
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p96 : Good 96 12 := page (by decide +kernel)
private theorem p108 : Good 108 12 := page (by decide +kernel)
private theorem p120 : Good 120 12 := page (by decide +kernel)
private theorem p132 : Good 132 12 := page (by decide +kernel)
private theorem p144 : Good 144 12 := page (by decide +kernel)
private theorem p156 : Good 156 12 := page (by decide +kernel)
private theorem p168 : Good 168 12 := page (by decide +kernel)
private theorem p180 : Good 180 12 := page (by decide +kernel)
theorem complete : Good 96 96 := (join (join (join p96 p108) (join p120 p132)) (join (join p144 p156) (join p168 p180)))
end CollatzConjecture.Row314SelectedReceiverBlock01
