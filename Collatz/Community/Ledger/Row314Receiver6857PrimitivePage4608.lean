import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage4608
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice4608 : Good 4608 16 := page (by decide +kernel)
private theorem slice4624 : Good 4624 16 := page (by decide +kernel)
private theorem slice4640 : Good 4640 16 := page (by decide +kernel)
private theorem slice4656 : Good 4656 16 := page (by decide +kernel)
private theorem slice4672 : Good 4672 16 := page (by decide +kernel)
private theorem slice4688 : Good 4688 16 := page (by decide +kernel)
private theorem slice4704 : Good 4704 16 := page (by decide +kernel)
private theorem slice4720 : Good 4720 16 := page (by decide +kernel)
private theorem slice4736 : Good 4736 16 := page (by decide +kernel)
private theorem slice4752 : Good 4752 16 := page (by decide +kernel)
private theorem slice4768 : Good 4768 16 := page (by decide +kernel)
private theorem slice4784 : Good 4784 16 := page (by decide +kernel)
private theorem slice4800 : Good 4800 16 := page (by decide +kernel)
private theorem slice4816 : Good 4816 16 := page (by decide +kernel)
private theorem slice4832 : Good 4832 16 := page (by decide +kernel)
private theorem slice4848 : Good 4848 16 := page (by decide +kernel)
private theorem slice4864 : Good 4864 1 := page (by decide +kernel)

theorem complete : Good 4608 257 := (join (join (join (join slice4608 slice4624) (join slice4640 slice4656)) (join (join slice4672 slice4688) (join slice4704 slice4720))) (join (join (join slice4736 slice4752) (join slice4768 slice4784)) (join (join slice4800 slice4816) (join slice4832 (join slice4848 slice4864)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage4608
