import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage0
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice0 : Good 0 16 := page (by decide +kernel)
private theorem slice16 : Good 16 16 := page (by decide +kernel)
private theorem slice32 : Good 32 16 := page (by decide +kernel)
private theorem slice48 : Good 48 16 := page (by decide +kernel)
private theorem slice64 : Good 64 16 := page (by decide +kernel)
private theorem slice80 : Good 80 16 := page (by decide +kernel)
private theorem slice96 : Good 96 16 := page (by decide +kernel)
private theorem slice112 : Good 112 16 := page (by decide +kernel)
private theorem slice128 : Good 128 16 := page (by decide +kernel)
private theorem slice144 : Good 144 16 := page (by decide +kernel)
private theorem slice160 : Good 160 16 := page (by decide +kernel)
private theorem slice176 : Good 176 16 := page (by decide +kernel)
private theorem slice192 : Good 192 16 := page (by decide +kernel)
private theorem slice208 : Good 208 16 := page (by decide +kernel)
private theorem slice224 : Good 224 16 := page (by decide +kernel)
private theorem slice240 : Good 240 16 := page (by decide +kernel)
private theorem slice256 : Good 256 16 := page (by decide +kernel)
private theorem slice272 : Good 272 16 := page (by decide +kernel)
private theorem slice288 : Good 288 16 := page (by decide +kernel)
private theorem slice304 : Good 304 16 := page (by decide +kernel)
private theorem slice320 : Good 320 16 := page (by decide +kernel)
private theorem slice336 : Good 336 16 := page (by decide +kernel)
private theorem slice352 : Good 352 16 := page (by decide +kernel)
private theorem slice368 : Good 368 16 := page (by decide +kernel)
private theorem slice384 : Good 384 16 := page (by decide +kernel)
private theorem slice400 : Good 400 16 := page (by decide +kernel)
private theorem slice416 : Good 416 16 := page (by decide +kernel)
private theorem slice432 : Good 432 16 := page (by decide +kernel)
private theorem slice448 : Good 448 16 := page (by decide +kernel)
private theorem slice464 : Good 464 16 := page (by decide +kernel)
private theorem slice480 : Good 480 16 := page (by decide +kernel)
private theorem slice496 : Good 496 16 := page (by decide +kernel)

theorem complete : Good 0 512 := (join (join (join (join (join slice0 slice16) (join slice32 slice48)) (join (join slice64 slice80) (join slice96 slice112))) (join (join (join slice128 slice144) (join slice160 slice176)) (join (join slice192 slice208) (join slice224 slice240)))) (join (join (join (join slice256 slice272) (join slice288 slice304)) (join (join slice320 slice336) (join slice352 slice368))) (join (join (join slice384 slice400) (join slice416 slice432)) (join (join slice448 slice464) (join slice480 slice496)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage0
