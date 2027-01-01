import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock02
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p192 : Good 192 12 := page (by decide +kernel)
private theorem p204 : Good 204 12 := page (by decide +kernel)
private theorem p216 : Good 216 12 := page (by decide +kernel)
private theorem p228 : Good 228 12 := page (by decide +kernel)
private theorem p240 : Good 240 12 := page (by decide +kernel)
private theorem p252 : Good 252 12 := page (by decide +kernel)
private theorem p264 : Good 264 12 := page (by decide +kernel)
private theorem p276 : Good 276 12 := page (by decide +kernel)
theorem complete : Good 192 96 := (join (join (join p192 p204) (join p216 p228)) (join (join p240 p252) (join p264 p276)))
end CollatzConjecture.Row314SelectedReceiverBlock02
