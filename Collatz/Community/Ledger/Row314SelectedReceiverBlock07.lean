import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock07
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p672 : Good 672 12 := page (by decide +kernel)
private theorem p684 : Good 684 12 := page (by decide +kernel)
private theorem p696 : Good 696 12 := page (by decide +kernel)
private theorem p708 : Good 708 12 := page (by decide +kernel)
private theorem p720 : Good 720 12 := page (by decide +kernel)
private theorem p732 : Good 732 12 := page (by decide +kernel)
private theorem p744 : Good 744 12 := page (by decide +kernel)
private theorem p756 : Good 756 12 := page (by decide +kernel)
theorem complete : Good 672 96 := (join (join (join p672 p684) (join p696 p708)) (join (join p720 p732) (join p744 p756)))
end CollatzConjecture.Row314SelectedReceiverBlock07
