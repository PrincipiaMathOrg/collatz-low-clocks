import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage1024
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice1024 : Good 1024 16 := page (by decide +kernel)
private theorem slice1040 : Good 1040 16 := page (by decide +kernel)
private theorem slice1056 : Good 1056 16 := page (by decide +kernel)
private theorem slice1072 : Good 1072 16 := page (by decide +kernel)
private theorem slice1088 : Good 1088 16 := page (by decide +kernel)
private theorem slice1104 : Good 1104 16 := page (by decide +kernel)
private theorem slice1120 : Good 1120 16 := page (by decide +kernel)
private theorem slice1136 : Good 1136 16 := page (by decide +kernel)
private theorem slice1152 : Good 1152 16 := page (by decide +kernel)
private theorem slice1168 : Good 1168 16 := page (by decide +kernel)
private theorem slice1184 : Good 1184 16 := page (by decide +kernel)
private theorem slice1200 : Good 1200 16 := page (by decide +kernel)
private theorem slice1216 : Good 1216 16 := page (by decide +kernel)
private theorem slice1232 : Good 1232 16 := page (by decide +kernel)
private theorem slice1248 : Good 1248 16 := page (by decide +kernel)
private theorem slice1264 : Good 1264 16 := page (by decide +kernel)
private theorem slice1280 : Good 1280 16 := page (by decide +kernel)
private theorem slice1296 : Good 1296 16 := page (by decide +kernel)
private theorem slice1312 : Good 1312 16 := page (by decide +kernel)
private theorem slice1328 : Good 1328 16 := page (by decide +kernel)
private theorem slice1344 : Good 1344 16 := page (by decide +kernel)
private theorem slice1360 : Good 1360 16 := page (by decide +kernel)
private theorem slice1376 : Good 1376 16 := page (by decide +kernel)
private theorem slice1392 : Good 1392 16 := page (by decide +kernel)
private theorem slice1408 : Good 1408 16 := page (by decide +kernel)
private theorem slice1424 : Good 1424 16 := page (by decide +kernel)
private theorem slice1440 : Good 1440 16 := page (by decide +kernel)
private theorem slice1456 : Good 1456 16 := page (by decide +kernel)
private theorem slice1472 : Good 1472 16 := page (by decide +kernel)
private theorem slice1488 : Good 1488 16 := page (by decide +kernel)
private theorem slice1504 : Good 1504 16 := page (by decide +kernel)
private theorem slice1520 : Good 1520 16 := page (by decide +kernel)

theorem complete : Good 1024 512 := (join (join (join (join (join slice1024 slice1040) (join slice1056 slice1072)) (join (join slice1088 slice1104) (join slice1120 slice1136))) (join (join (join slice1152 slice1168) (join slice1184 slice1200)) (join (join slice1216 slice1232) (join slice1248 slice1264)))) (join (join (join (join slice1280 slice1296) (join slice1312 slice1328)) (join (join slice1344 slice1360) (join slice1376 slice1392))) (join (join (join slice1408 slice1424) (join slice1440 slice1456)) (join (join slice1472 slice1488) (join slice1504 slice1520)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage1024
