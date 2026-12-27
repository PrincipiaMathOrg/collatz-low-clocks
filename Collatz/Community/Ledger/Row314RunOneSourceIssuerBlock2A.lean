import Collatz.Community.Ledger.Row314RunOneSourceIssuerTest

namespace CollatzConjecture.Row314RunOneSourceIssuerBlock2A
open Row314RunOneSourceIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem shard3264 : Good 3264 24 := page (by decide +kernel)
private theorem shard3288 : Good 3288 24 := page (by decide +kernel)
private theorem shard3312 : Good 3312 24 := page (by decide +kernel)
private theorem shard3336 : Good 3336 24 := page (by decide +kernel)
private theorem range3264 : Good 3264 96 := (join (join shard3264 shard3288) (join shard3312 shard3336))
private theorem shard3360 : Good 3360 24 := page (by decide +kernel)
private theorem shard3384 : Good 3384 24 := page (by decide +kernel)
private theorem shard3408 : Good 3408 24 := page (by decide +kernel)
private theorem shard3432 : Good 3432 24 := page (by decide +kernel)
private theorem range3360 : Good 3360 96 := (join (join shard3360 shard3384) (join shard3408 shard3432))
private theorem shard3456 : Good 3456 24 := page (by decide +kernel)
private theorem shard3480 : Good 3480 24 := page (by decide +kernel)
private theorem shard3504 : Good 3504 24 := page (by decide +kernel)
private theorem shard3528 : Good 3528 24 := page (by decide +kernel)
private theorem range3456 : Good 3456 96 := (join (join shard3456 shard3480) (join shard3504 shard3528))
private theorem shard3552 : Good 3552 24 := page (by decide +kernel)
private theorem shard3576 : Good 3576 24 := page (by decide +kernel)
private theorem shard3600 : Good 3600 24 := page (by decide +kernel)
private theorem shard3624 : Good 3624 24 := page (by decide +kernel)
private theorem range3552 : Good 3552 96 := (join (join shard3552 shard3576) (join shard3600 shard3624))
private theorem shard3648 : Good 3648 24 := page (by decide +kernel)
private theorem shard3672 : Good 3672 24 := page (by decide +kernel)
private theorem shard3696 : Good 3696 24 := page (by decide +kernel)
private theorem shard3720 : Good 3720 24 := page (by decide +kernel)
private theorem range3648 : Good 3648 96 := (join (join shard3648 shard3672) (join shard3696 shard3720))
private theorem shard3744 : Good 3744 24 := page (by decide +kernel)
private theorem shard3768 : Good 3768 24 := page (by decide +kernel)
private theorem shard3792 : Good 3792 24 := page (by decide +kernel)
private theorem shard3816 : Good 3816 24 := page (by decide +kernel)
private theorem range3744 : Good 3744 96 := (join (join shard3744 shard3768) (join shard3792 shard3816))

theorem complete : Good 3264 576 :=
  (join (join range3264 (join range3360 range3456)) (join range3552 (join range3648 range3744)))
end CollatzConjecture.Row314RunOneSourceIssuerBlock2A
