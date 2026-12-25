import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage3584
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice3584 : Good 3584 16 := page (by decide +kernel)
private theorem slice3600 : Good 3600 16 := page (by decide +kernel)
private theorem slice3616 : Good 3616 16 := page (by decide +kernel)
private theorem slice3632 : Good 3632 16 := page (by decide +kernel)
private theorem slice3648 : Good 3648 16 := page (by decide +kernel)
private theorem slice3664 : Good 3664 16 := page (by decide +kernel)
private theorem slice3680 : Good 3680 16 := page (by decide +kernel)
private theorem slice3696 : Good 3696 16 := page (by decide +kernel)
private theorem slice3712 : Good 3712 16 := page (by decide +kernel)
private theorem slice3728 : Good 3728 16 := page (by decide +kernel)
private theorem slice3744 : Good 3744 16 := page (by decide +kernel)
private theorem slice3760 : Good 3760 16 := page (by decide +kernel)
private theorem slice3776 : Good 3776 16 := page (by decide +kernel)
private theorem slice3792 : Good 3792 16 := page (by decide +kernel)
private theorem slice3808 : Good 3808 16 := page (by decide +kernel)
private theorem slice3824 : Good 3824 16 := page (by decide +kernel)
private theorem slice3840 : Good 3840 16 := page (by decide +kernel)
private theorem slice3856 : Good 3856 16 := page (by decide +kernel)
private theorem slice3872 : Good 3872 16 := page (by decide +kernel)
private theorem slice3888 : Good 3888 16 := page (by decide +kernel)
private theorem slice3904 : Good 3904 16 := page (by decide +kernel)
private theorem slice3920 : Good 3920 16 := page (by decide +kernel)
private theorem slice3936 : Good 3936 16 := page (by decide +kernel)
private theorem slice3952 : Good 3952 16 := page (by decide +kernel)
private theorem slice3968 : Good 3968 16 := page (by decide +kernel)
private theorem slice3984 : Good 3984 16 := page (by decide +kernel)
private theorem slice4000 : Good 4000 16 := page (by decide +kernel)
private theorem slice4016 : Good 4016 16 := page (by decide +kernel)
private theorem slice4032 : Good 4032 16 := page (by decide +kernel)
private theorem slice4048 : Good 4048 16 := page (by decide +kernel)
private theorem slice4064 : Good 4064 16 := page (by decide +kernel)
private theorem slice4080 : Good 4080 16 := page (by decide +kernel)

theorem complete : Good 3584 512 := (join (join (join (join (join slice3584 slice3600) (join slice3616 slice3632)) (join (join slice3648 slice3664) (join slice3680 slice3696))) (join (join (join slice3712 slice3728) (join slice3744 slice3760)) (join (join slice3776 slice3792) (join slice3808 slice3824)))) (join (join (join (join slice3840 slice3856) (join slice3872 slice3888)) (join (join slice3904 slice3920) (join slice3936 slice3952))) (join (join (join slice3968 slice3984) (join slice4000 slice4016)) (join (join slice4032 slice4048) (join slice4064 slice4080)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage3584
