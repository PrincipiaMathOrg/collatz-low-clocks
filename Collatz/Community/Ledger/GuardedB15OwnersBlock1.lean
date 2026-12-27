import Collatz.Community.Ledger.GuardedB15Owners

namespace CollatzConjecture.GuardedB15OwnersBlock1
open GuardedB15Owners
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem r2496 : Good 2496 96 := page (by decide +kernel)
private theorem r2592 : Good 2592 96 := page (by decide +kernel)
private theorem r2688 : Good 2688 96 := page (by decide +kernel)
private theorem r2784 : Good 2784 96 := page (by decide +kernel)
private theorem r2880 : Good 2880 96 := page (by decide +kernel)
private theorem r2976 : Good 2976 96 := page (by decide +kernel)
private theorem r3072 : Good 3072 96 := page (by decide +kernel)
private theorem r3168 : Good 3168 96 := page (by decide +kernel)
private theorem r3264 : Good 3264 96 := page (by decide +kernel)
private theorem r3360 : Good 3360 96 := page (by decide +kernel)
private theorem r3456 : Good 3456 96 := page (by decide +kernel)
private theorem r3552 : Good 3552 96 := page (by decide +kernel)
private theorem r3648 : Good 3648 96 := page (by decide +kernel)
private theorem r3744 : Good 3744 96 := page (by decide +kernel)
private theorem r3840 : Good 3840 96 := page (by decide +kernel)
private theorem r3936 : Good 3936 96 := page (by decide +kernel)
private theorem r4032 : Good 4032 96 := page (by decide +kernel)
private theorem r4128 : Good 4128 96 := page (by decide +kernel)
private theorem r4224 : Good 4224 96 := page (by decide +kernel)
private theorem r4320 : Good 4320 96 := page (by decide +kernel)
private theorem r4416 : Good 4416 96 := page (by decide +kernel)
private theorem r4512 : Good 4512 96 := page (by decide +kernel)
private theorem r4608 : Good 4608 96 := page (by decide +kernel)
private theorem r4704 : Good 4704 96 := page (by decide +kernel)
private theorem r4800 : Good 4800 65 := page (by decide +kernel)

/-- Owner check for nodes 2496..4864 of the composite-five graph. -/
theorem complete : Good 2496 2369 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join r2496 r2592) r2688) r2784) r2880) r2976) r3072) r3168) r3264) r3360) r3456) r3552) r3648) r3744) r3840) r3936) r4032) r4128) r4224) r4320) r4416) r4512) r4608) r4704) r4800)

end CollatzConjecture.GuardedB15OwnersBlock1
