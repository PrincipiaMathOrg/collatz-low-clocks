import Collatz.Community.Ledger.Row314RunOneSourceIssuerTest

namespace CollatzConjecture.Row314RunOneSourceIssuerBlock1C
open Row314RunOneSourceIssuerTest
set_option maxHeartbeats 100000000
set_option maxRecDepth 160000

private theorem shard2784 : Good 2784 24 := page (by decide +kernel)
private theorem shard2808 : Good 2808 24 := page (by decide +kernel)
private theorem shard2832 : Good 2832 24 := page (by decide +kernel)
private theorem shard2856 : Good 2856 24 := page (by decide +kernel)
private theorem range2784 : Good 2784 96 := (join (join shard2784 shard2808) (join shard2832 shard2856))
private theorem shard2880 : Good 2880 24 := page (by decide +kernel)
private theorem shard2904 : Good 2904 24 := page (by decide +kernel)
private theorem shard2928 : Good 2928 24 := page (by decide +kernel)
private theorem shard2952 : Good 2952 24 := page (by decide +kernel)
private theorem range2880 : Good 2880 96 := (join (join shard2880 shard2904) (join shard2928 shard2952))
private theorem shard2976 : Good 2976 24 := page (by decide +kernel)
private theorem shard3000 : Good 3000 24 := page (by decide +kernel)
private theorem shard3024 : Good 3024 24 := page (by decide +kernel)
private theorem shard3048 : Good 3048 24 := page (by decide +kernel)
private theorem range2976 : Good 2976 96 := (join (join shard2976 shard3000) (join shard3024 shard3048))
private theorem shard3072 : Good 3072 24 := page (by decide +kernel)
private theorem shard3096 : Good 3096 24 := page (by decide +kernel)
private theorem shard3120 : Good 3120 24 := page (by decide +kernel)
private theorem shard3144 : Good 3144 24 := page (by decide +kernel)
private theorem range3072 : Good 3072 96 := (join (join shard3072 shard3096) (join shard3120 shard3144))
private theorem shard3168 : Good 3168 24 := page (by decide +kernel)
private theorem shard3192 : Good 3192 24 := page (by decide +kernel)
private theorem shard3216 : Good 3216 24 := page (by decide +kernel)
private theorem shard3240 : Good 3240 24 := page (by decide +kernel)
private theorem range3168 : Good 3168 96 := (join (join shard3168 shard3192) (join shard3216 shard3240))

theorem complete : Good 2784 480 :=
  (join (join range2784 range2880) (join range2976 (join range3072 range3168)))
end CollatzConjecture.Row314RunOneSourceIssuerBlock1C
