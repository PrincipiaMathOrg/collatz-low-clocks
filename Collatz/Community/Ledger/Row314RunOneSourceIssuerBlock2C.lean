import Collatz.Community.Ledger.Row314RunOneSourceIssuerTest

namespace CollatzConjecture.Row314RunOneSourceIssuerBlock2C
open Row314RunOneSourceIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem shard4416 : Good 4416 24 := page (by decide +kernel)
private theorem shard4440 : Good 4440 24 := page (by decide +kernel)
private theorem shard4464 : Good 4464 24 := page (by decide +kernel)
private theorem shard4488 : Good 4488 24 := page (by decide +kernel)
private theorem range4416 : Good 4416 96 := (join (join shard4416 shard4440) (join shard4464 shard4488))
private theorem shard4512 : Good 4512 24 := page (by decide +kernel)
private theorem shard4536 : Good 4536 24 := page (by decide +kernel)
private theorem shard4560 : Good 4560 24 := page (by decide +kernel)
private theorem shard4584 : Good 4584 24 := page (by decide +kernel)
private theorem range4512 : Good 4512 96 := (join (join shard4512 shard4536) (join shard4560 shard4584))
private theorem shard4608 : Good 4608 24 := page (by decide +kernel)
private theorem shard4632 : Good 4632 24 := page (by decide +kernel)
private theorem shard4656 : Good 4656 24 := page (by decide +kernel)
private theorem shard4680 : Good 4680 24 := page (by decide +kernel)
private theorem range4608 : Good 4608 96 := (join (join shard4608 shard4632) (join shard4656 shard4680))
private theorem shard4704 : Good 4704 24 := page (by decide +kernel)
private theorem shard4728 : Good 4728 24 := page (by decide +kernel)
private theorem shard4752 : Good 4752 24 := page (by decide +kernel)
private theorem shard4776 : Good 4776 24 := page (by decide +kernel)
private theorem range4704 : Good 4704 96 := (join (join shard4704 shard4728) (join shard4752 shard4776))
private theorem shard4800 : Good 4800 24 := page (by decide +kernel)
private theorem shard4824 : Good 4824 24 := page (by decide +kernel)
private theorem shard4848 : Good 4848 17 := page (by decide +kernel)
private theorem range4800 : Good 4800 65 := (join shard4800 (join shard4824 shard4848))

theorem complete : Good 4416 449 :=
  (join (join range4416 range4512) (join range4608 (join range4704 range4800)))
end CollatzConjecture.Row314RunOneSourceIssuerBlock2C
