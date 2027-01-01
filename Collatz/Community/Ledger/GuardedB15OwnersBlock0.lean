import Collatz.Community.Ledger.GuardedB15Owners

namespace CollatzConjecture.GuardedB15OwnersBlock0
open GuardedB15Owners
set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem r0 : Good 0 96 := page (by decide +kernel)
private theorem r96 : Good 96 96 := page (by decide +kernel)
private theorem r192 : Good 192 96 := page (by decide +kernel)
private theorem r288 : Good 288 96 := page (by decide +kernel)
private theorem r384 : Good 384 96 := page (by decide +kernel)
private theorem r480 : Good 480 96 := page (by decide +kernel)
private theorem r576 : Good 576 96 := page (by decide +kernel)
private theorem r672 : Good 672 96 := page (by decide +kernel)
private theorem r768 : Good 768 96 := page (by decide +kernel)
private theorem r864 : Good 864 96 := page (by decide +kernel)
private theorem r960 : Good 960 96 := page (by decide +kernel)
private theorem r1056 : Good 1056 96 := page (by decide +kernel)
private theorem r1152 : Good 1152 96 := page (by decide +kernel)
private theorem r1248 : Good 1248 96 := page (by decide +kernel)
private theorem r1344 : Good 1344 96 := page (by decide +kernel)
private theorem r1440 : Good 1440 96 := page (by decide +kernel)
private theorem r1536 : Good 1536 96 := page (by decide +kernel)
private theorem r1632 : Good 1632 96 := page (by decide +kernel)
private theorem r1728 : Good 1728 96 := page (by decide +kernel)
private theorem r1824 : Good 1824 96 := page (by decide +kernel)
private theorem r1920 : Good 1920 96 := page (by decide +kernel)
private theorem r2016 : Good 2016 96 := page (by decide +kernel)
private theorem r2112 : Good 2112 96 := page (by decide +kernel)
private theorem r2208 : Good 2208 96 := page (by decide +kernel)
private theorem r2304 : Good 2304 96 := page (by decide +kernel)
private theorem r2400 : Good 2400 96 := page (by decide +kernel)

/-- Owner check for nodes 0..2495 of the composite-five graph. -/
theorem complete : Good 0 2496 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join r0 r96) r192) r288) r384) r480) r576) r672) r768) r864) r960) r1056) r1152) r1248) r1344) r1440) r1536) r1632) r1728) r1824) r1920) r2016) r2112) r2208) r2304) r2400)

end CollatzConjecture.GuardedB15OwnersBlock0
