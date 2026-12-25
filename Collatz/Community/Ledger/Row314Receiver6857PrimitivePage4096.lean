import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage4096
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice4096 : Good 4096 16 := page (by decide +kernel)
private theorem slice4112 : Good 4112 16 := page (by decide +kernel)
private theorem slice4128 : Good 4128 16 := page (by decide +kernel)
private theorem slice4144 : Good 4144 16 := page (by decide +kernel)
private theorem slice4160 : Good 4160 16 := page (by decide +kernel)
private theorem slice4176 : Good 4176 16 := page (by decide +kernel)
private theorem slice4192 : Good 4192 16 := page (by decide +kernel)
private theorem slice4208 : Good 4208 16 := page (by decide +kernel)
private theorem slice4224 : Good 4224 16 := page (by decide +kernel)
private theorem slice4240 : Good 4240 16 := page (by decide +kernel)
private theorem slice4256 : Good 4256 16 := page (by decide +kernel)
private theorem slice4272 : Good 4272 16 := page (by decide +kernel)
private theorem slice4288 : Good 4288 16 := page (by decide +kernel)
private theorem slice4304 : Good 4304 16 := page (by decide +kernel)
private theorem slice4320 : Good 4320 16 := page (by decide +kernel)
private theorem slice4336 : Good 4336 16 := page (by decide +kernel)
private theorem slice4352 : Good 4352 16 := page (by decide +kernel)
private theorem slice4368 : Good 4368 16 := page (by decide +kernel)
private theorem slice4384 : Good 4384 16 := page (by decide +kernel)
private theorem slice4400 : Good 4400 16 := page (by decide +kernel)
private theorem slice4416 : Good 4416 16 := page (by decide +kernel)
private theorem slice4432 : Good 4432 16 := page (by decide +kernel)
private theorem slice4448 : Good 4448 16 := page (by decide +kernel)
private theorem slice4464 : Good 4464 16 := page (by decide +kernel)
private theorem slice4480 : Good 4480 16 := page (by decide +kernel)
private theorem slice4496 : Good 4496 16 := page (by decide +kernel)
private theorem slice4512 : Good 4512 16 := page (by decide +kernel)
private theorem slice4528 : Good 4528 16 := page (by decide +kernel)
private theorem slice4544 : Good 4544 16 := page (by decide +kernel)
private theorem slice4560 : Good 4560 16 := page (by decide +kernel)
private theorem slice4576 : Good 4576 16 := page (by decide +kernel)
private theorem slice4592 : Good 4592 16 := page (by decide +kernel)

theorem complete : Good 4096 512 := (join (join (join (join (join slice4096 slice4112) (join slice4128 slice4144)) (join (join slice4160 slice4176) (join slice4192 slice4208))) (join (join (join slice4224 slice4240) (join slice4256 slice4272)) (join (join slice4288 slice4304) (join slice4320 slice4336)))) (join (join (join (join slice4352 slice4368) (join slice4384 slice4400)) (join (join slice4416 slice4432) (join slice4448 slice4464))) (join (join (join slice4480 slice4496) (join slice4512 slice4528)) (join (join slice4544 slice4560) (join slice4576 slice4592)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage4096
