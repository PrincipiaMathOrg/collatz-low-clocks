import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage3072
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice3072 : Good 3072 16 := page (by decide +kernel)
private theorem slice3088 : Good 3088 16 := page (by decide +kernel)
private theorem slice3104 : Good 3104 16 := page (by decide +kernel)
private theorem slice3120 : Good 3120 16 := page (by decide +kernel)
private theorem slice3136 : Good 3136 16 := page (by decide +kernel)
private theorem slice3152 : Good 3152 16 := page (by decide +kernel)
private theorem slice3168 : Good 3168 16 := page (by decide +kernel)
private theorem slice3184 : Good 3184 16 := page (by decide +kernel)
private theorem slice3200 : Good 3200 16 := page (by decide +kernel)
private theorem slice3216 : Good 3216 16 := page (by decide +kernel)
private theorem slice3232 : Good 3232 16 := page (by decide +kernel)
private theorem slice3248 : Good 3248 16 := page (by decide +kernel)
private theorem slice3264 : Good 3264 16 := page (by decide +kernel)
private theorem slice3280 : Good 3280 16 := page (by decide +kernel)
private theorem slice3296 : Good 3296 16 := page (by decide +kernel)
private theorem slice3312 : Good 3312 16 := page (by decide +kernel)
private theorem slice3328 : Good 3328 16 := page (by decide +kernel)
private theorem slice3344 : Good 3344 16 := page (by decide +kernel)
private theorem slice3360 : Good 3360 16 := page (by decide +kernel)
private theorem slice3376 : Good 3376 16 := page (by decide +kernel)
private theorem slice3392 : Good 3392 16 := page (by decide +kernel)
private theorem slice3408 : Good 3408 16 := page (by decide +kernel)
private theorem slice3424 : Good 3424 16 := page (by decide +kernel)
private theorem slice3440 : Good 3440 16 := page (by decide +kernel)
private theorem slice3456 : Good 3456 16 := page (by decide +kernel)
private theorem slice3472 : Good 3472 16 := page (by decide +kernel)
private theorem slice3488 : Good 3488 16 := page (by decide +kernel)
private theorem slice3504 : Good 3504 16 := page (by decide +kernel)
private theorem slice3520 : Good 3520 16 := page (by decide +kernel)
private theorem slice3536 : Good 3536 16 := page (by decide +kernel)
private theorem slice3552 : Good 3552 16 := page (by decide +kernel)
private theorem slice3568 : Good 3568 16 := page (by decide +kernel)

theorem complete : Good 3072 512 := (join (join (join (join (join slice3072 slice3088) (join slice3104 slice3120)) (join (join slice3136 slice3152) (join slice3168 slice3184))) (join (join (join slice3200 slice3216) (join slice3232 slice3248)) (join (join slice3264 slice3280) (join slice3296 slice3312)))) (join (join (join (join slice3328 slice3344) (join slice3360 slice3376)) (join (join slice3392 slice3408) (join slice3424 slice3440))) (join (join (join slice3456 slice3472) (join slice3488 slice3504)) (join (join slice3520 slice3536) (join slice3552 slice3568)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage3072
