import Collatz.Community.Ledger.Row314SelectedReceiverTest

namespace CollatzConjecture.Row314SelectedReceiverBlock09
open Row314SelectedReceiverTest (Good page join)
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000
private theorem p864 : Good 864 12 := page (by decide +kernel)
private theorem p876 : Good 876 12 := page (by decide +kernel)
private theorem p888 : Good 888 12 := page (by decide +kernel)
private theorem p900 : Good 900 12 := page (by decide +kernel)
private theorem p912 : Good 912 12 := page (by decide +kernel)
private theorem p924 : Good 924 12 := page (by decide +kernel)
private theorem p936 : Good 936 12 := page (by decide +kernel)
private theorem p948 : Good 948 12 := page (by decide +kernel)
theorem complete : Good 864 96 := (join (join (join p864 p876) (join p888 p900)) (join (join p912 p924) (join p936 p948)))
end CollatzConjecture.Row314SelectedReceiverBlock09
