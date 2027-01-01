import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock29
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p2784 : Good 2784 12 := page (by decide +kernel)
private theorem p2796 : Good 2796 12 := page (by decide +kernel)
private theorem p2808 : Good 2808 12 := page (by decide +kernel)
private theorem p2820 : Good 2820 12 := page (by decide +kernel)
private theorem p2832 : Good 2832 12 := page (by decide +kernel)
private theorem p2844 : Good 2844 12 := page (by decide +kernel)
private theorem p2856 : Good 2856 12 := page (by decide +kernel)
private theorem p2868 : Good 2868 12 := page (by decide +kernel)
theorem complete : Good 2784 96 := (join (join (join p2784 p2796) (join p2808 p2820)) (join (join p2832 p2844) (join p2856 p2868)))
end CollatzConjecture.Row314SelectedReceiverBlock29
