import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage2560
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice2560 : Good 2560 16 := page (by decide +kernel)
private theorem slice2576 : Good 2576 16 := page (by decide +kernel)
private theorem slice2592 : Good 2592 16 := page (by decide +kernel)
private theorem slice2608 : Good 2608 16 := page (by decide +kernel)
private theorem slice2624 : Good 2624 16 := page (by decide +kernel)
private theorem slice2640 : Good 2640 16 := page (by decide +kernel)
private theorem slice2656 : Good 2656 16 := page (by decide +kernel)
private theorem slice2672 : Good 2672 16 := page (by decide +kernel)
private theorem slice2688 : Good 2688 16 := page (by decide +kernel)
private theorem slice2704 : Good 2704 16 := page (by decide +kernel)
private theorem slice2720 : Good 2720 16 := page (by decide +kernel)
private theorem slice2736 : Good 2736 16 := page (by decide +kernel)
private theorem slice2752 : Good 2752 16 := page (by decide +kernel)
private theorem slice2768 : Good 2768 16 := page (by decide +kernel)
private theorem slice2784 : Good 2784 16 := page (by decide +kernel)
private theorem slice2800 : Good 2800 16 := page (by decide +kernel)
private theorem slice2816 : Good 2816 16 := page (by decide +kernel)
private theorem slice2832 : Good 2832 16 := page (by decide +kernel)
private theorem slice2848 : Good 2848 16 := page (by decide +kernel)
private theorem slice2864 : Good 2864 16 := page (by decide +kernel)
private theorem slice2880 : Good 2880 16 := page (by decide +kernel)
private theorem slice2896 : Good 2896 16 := page (by decide +kernel)
private theorem slice2912 : Good 2912 16 := page (by decide +kernel)
private theorem slice2928 : Good 2928 16 := page (by decide +kernel)
private theorem slice2944 : Good 2944 16 := page (by decide +kernel)
private theorem slice2960 : Good 2960 16 := page (by decide +kernel)
private theorem slice2976 : Good 2976 16 := page (by decide +kernel)
private theorem slice2992 : Good 2992 16 := page (by decide +kernel)
private theorem slice3008 : Good 3008 16 := page (by decide +kernel)
private theorem slice3024 : Good 3024 16 := page (by decide +kernel)
private theorem slice3040 : Good 3040 16 := page (by decide +kernel)
private theorem slice3056 : Good 3056 16 := page (by decide +kernel)

theorem complete : Good 2560 512 := (join (join (join (join (join slice2560 slice2576) (join slice2592 slice2608)) (join (join slice2624 slice2640) (join slice2656 slice2672))) (join (join (join slice2688 slice2704) (join slice2720 slice2736)) (join (join slice2752 slice2768) (join slice2784 slice2800)))) (join (join (join (join slice2816 slice2832) (join slice2848 slice2864)) (join (join slice2880 slice2896) (join slice2912 slice2928))) (join (join (join slice2944 slice2960) (join slice2976 slice2992)) (join (join slice3008 slice3024) (join slice3040 slice3056)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage2560
