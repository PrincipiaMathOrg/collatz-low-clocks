import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage2048
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice2048 : Good 2048 16 := page (by decide +kernel)
private theorem slice2064 : Good 2064 16 := page (by decide +kernel)
private theorem slice2080 : Good 2080 16 := page (by decide +kernel)
private theorem slice2096 : Good 2096 16 := page (by decide +kernel)
private theorem slice2112 : Good 2112 16 := page (by decide +kernel)
private theorem slice2128 : Good 2128 16 := page (by decide +kernel)
private theorem slice2144 : Good 2144 16 := page (by decide +kernel)
private theorem slice2160 : Good 2160 16 := page (by decide +kernel)
private theorem slice2176 : Good 2176 16 := page (by decide +kernel)
private theorem slice2192 : Good 2192 16 := page (by decide +kernel)
private theorem slice2208 : Good 2208 16 := page (by decide +kernel)
private theorem slice2224 : Good 2224 16 := page (by decide +kernel)
private theorem slice2240 : Good 2240 16 := page (by decide +kernel)
private theorem slice2256 : Good 2256 16 := page (by decide +kernel)
private theorem slice2272 : Good 2272 16 := page (by decide +kernel)
private theorem slice2288 : Good 2288 16 := page (by decide +kernel)
private theorem slice2304 : Good 2304 16 := page (by decide +kernel)
private theorem slice2320 : Good 2320 16 := page (by decide +kernel)
private theorem slice2336 : Good 2336 16 := page (by decide +kernel)
private theorem slice2352 : Good 2352 16 := page (by decide +kernel)
private theorem slice2368 : Good 2368 16 := page (by decide +kernel)
private theorem slice2384 : Good 2384 16 := page (by decide +kernel)
private theorem slice2400 : Good 2400 16 := page (by decide +kernel)
private theorem slice2416 : Good 2416 16 := page (by decide +kernel)
private theorem slice2432 : Good 2432 16 := page (by decide +kernel)
private theorem slice2448 : Good 2448 16 := page (by decide +kernel)
private theorem slice2464 : Good 2464 16 := page (by decide +kernel)
private theorem slice2480 : Good 2480 16 := page (by decide +kernel)
private theorem slice2496 : Good 2496 16 := page (by decide +kernel)
private theorem slice2512 : Good 2512 16 := page (by decide +kernel)
private theorem slice2528 : Good 2528 16 := page (by decide +kernel)
private theorem slice2544 : Good 2544 16 := page (by decide +kernel)

theorem complete : Good 2048 512 := (join (join (join (join (join slice2048 slice2064) (join slice2080 slice2096)) (join (join slice2112 slice2128) (join slice2144 slice2160))) (join (join (join slice2176 slice2192) (join slice2208 slice2224)) (join (join slice2240 slice2256) (join slice2272 slice2288)))) (join (join (join (join slice2304 slice2320) (join slice2336 slice2352)) (join (join slice2368 slice2384) (join slice2400 slice2416))) (join (join (join slice2432 slice2448) (join slice2464 slice2480)) (join (join slice2496 slice2512) (join slice2528 slice2544)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage2048
