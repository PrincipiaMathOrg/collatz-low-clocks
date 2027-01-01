import Collatz.Community.Ledger.Row314RunOneSourceIssuerTest

namespace CollatzConjecture.Row314RunOneSourceIssuerBlock1B
open Row314RunOneSourceIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem shard2208 : Good 2208 24 := page (by decide +kernel)
private theorem shard2232 : Good 2232 24 := page (by decide +kernel)
private theorem shard2256 : Good 2256 24 := page (by decide +kernel)
private theorem shard2280 : Good 2280 24 := page (by decide +kernel)
private theorem range2208 : Good 2208 96 := (join (join shard2208 shard2232) (join shard2256 shard2280))
private theorem shard2304 : Good 2304 24 := page (by decide +kernel)
private theorem shard2328 : Good 2328 24 := page (by decide +kernel)
private theorem shard2352 : Good 2352 24 := page (by decide +kernel)
private theorem shard2376 : Good 2376 24 := page (by decide +kernel)
private theorem range2304 : Good 2304 96 := (join (join shard2304 shard2328) (join shard2352 shard2376))
private theorem shard2400 : Good 2400 24 := page (by decide +kernel)
private theorem shard2424 : Good 2424 24 := page (by decide +kernel)
private theorem shard2448 : Good 2448 24 := page (by decide +kernel)
private theorem shard2472 : Good 2472 24 := page (by decide +kernel)
private theorem range2400 : Good 2400 96 := (join (join shard2400 shard2424) (join shard2448 shard2472))
private theorem shard2496 : Good 2496 24 := page (by decide +kernel)
private theorem shard2520 : Good 2520 24 := page (by decide +kernel)
private theorem shard2544 : Good 2544 24 := page (by decide +kernel)
private theorem shard2568 : Good 2568 24 := page (by decide +kernel)
private theorem range2496 : Good 2496 96 := (join (join shard2496 shard2520) (join shard2544 shard2568))
private theorem shard2592 : Good 2592 24 := page (by decide +kernel)
private theorem shard2616 : Good 2616 24 := page (by decide +kernel)
private theorem shard2640 : Good 2640 24 := page (by decide +kernel)
private theorem shard2664 : Good 2664 24 := page (by decide +kernel)
private theorem range2592 : Good 2592 96 := (join (join shard2592 shard2616) (join shard2640 shard2664))
private theorem shard2688 : Good 2688 24 := page (by decide +kernel)
private theorem shard2712 : Good 2712 24 := page (by decide +kernel)
private theorem shard2736 : Good 2736 24 := page (by decide +kernel)
private theorem shard2760 : Good 2760 24 := page (by decide +kernel)
private theorem range2688 : Good 2688 96 := (join (join shard2688 shard2712) (join shard2736 shard2760))

theorem complete : Good 2208 576 :=
  (join (join range2208 (join range2304 range2400)) (join range2496 (join range2592 range2688)))
end CollatzConjecture.Row314RunOneSourceIssuerBlock1B
