import Collatz.Community.Ledger.Row314RunOneSourceIssuerTest

namespace CollatzConjecture.Row314RunOneSourceIssuerBlock2B
open Row314RunOneSourceIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem shard3840 : Good 3840 24 := page (by decide +kernel)
private theorem shard3864 : Good 3864 24 := page (by decide +kernel)
private theorem shard3888 : Good 3888 24 := page (by decide +kernel)
private theorem shard3912 : Good 3912 24 := page (by decide +kernel)
private theorem range3840 : Good 3840 96 := (join (join shard3840 shard3864) (join shard3888 shard3912))
private theorem shard3936 : Good 3936 24 := page (by decide +kernel)
private theorem shard3960 : Good 3960 24 := page (by decide +kernel)
private theorem shard3984 : Good 3984 24 := page (by decide +kernel)
private theorem shard4008 : Good 4008 24 := page (by decide +kernel)
private theorem range3936 : Good 3936 96 := (join (join shard3936 shard3960) (join shard3984 shard4008))
private theorem shard4032 : Good 4032 24 := page (by decide +kernel)
private theorem shard4056 : Good 4056 24 := page (by decide +kernel)
private theorem shard4080 : Good 4080 24 := page (by decide +kernel)
private theorem shard4104 : Good 4104 24 := page (by decide +kernel)
private theorem range4032 : Good 4032 96 := (join (join shard4032 shard4056) (join shard4080 shard4104))
private theorem shard4128 : Good 4128 24 := page (by decide +kernel)
private theorem shard4152 : Good 4152 24 := page (by decide +kernel)
private theorem shard4176 : Good 4176 24 := page (by decide +kernel)
private theorem shard4200 : Good 4200 24 := page (by decide +kernel)
private theorem range4128 : Good 4128 96 := (join (join shard4128 shard4152) (join shard4176 shard4200))
private theorem shard4224 : Good 4224 24 := page (by decide +kernel)
private theorem shard4248 : Good 4248 24 := page (by decide +kernel)
private theorem shard4272 : Good 4272 24 := page (by decide +kernel)
private theorem shard4296 : Good 4296 24 := page (by decide +kernel)
private theorem range4224 : Good 4224 96 := (join (join shard4224 shard4248) (join shard4272 shard4296))
private theorem shard4320 : Good 4320 24 := page (by decide +kernel)
private theorem shard4344 : Good 4344 24 := page (by decide +kernel)
private theorem shard4368 : Good 4368 24 := page (by decide +kernel)
private theorem shard4392 : Good 4392 24 := page (by decide +kernel)
private theorem range4320 : Good 4320 96 := (join (join shard4320 shard4344) (join shard4368 shard4392))

theorem complete : Good 3840 576 :=
  (join (join range3840 (join range3936 range4032)) (join range4128 (join range4224 range4320)))
end CollatzConjecture.Row314RunOneSourceIssuerBlock2B
