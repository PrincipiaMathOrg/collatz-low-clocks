import Collatz.Community.Ledger.Row314Receiver6857PrimitiveTest

namespace CollatzConjecture.Row314Receiver6857PrimitivePage512
open Row314Receiver6857PrimitiveTest
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

private theorem slice512 : Good 512 16 := page (by decide +kernel)
private theorem slice528 : Good 528 16 := page (by decide +kernel)
private theorem slice544 : Good 544 16 := page (by decide +kernel)
private theorem slice560 : Good 560 16 := page (by decide +kernel)
private theorem slice576 : Good 576 16 := page (by decide +kernel)
private theorem slice592 : Good 592 16 := page (by decide +kernel)
private theorem slice608 : Good 608 16 := page (by decide +kernel)
private theorem slice624 : Good 624 16 := page (by decide +kernel)
private theorem slice640 : Good 640 16 := page (by decide +kernel)
private theorem slice656 : Good 656 16 := page (by decide +kernel)
private theorem slice672 : Good 672 16 := page (by decide +kernel)
private theorem slice688 : Good 688 16 := page (by decide +kernel)
private theorem slice704 : Good 704 16 := page (by decide +kernel)
private theorem slice720 : Good 720 16 := page (by decide +kernel)
private theorem slice736 : Good 736 16 := page (by decide +kernel)
private theorem slice752 : Good 752 16 := page (by decide +kernel)
private theorem slice768 : Good 768 16 := page (by decide +kernel)
private theorem slice784 : Good 784 16 := page (by decide +kernel)
private theorem slice800 : Good 800 16 := page (by decide +kernel)
private theorem slice816 : Good 816 16 := page (by decide +kernel)
private theorem slice832 : Good 832 16 := page (by decide +kernel)
private theorem slice848 : Good 848 16 := page (by decide +kernel)
private theorem slice864 : Good 864 16 := page (by decide +kernel)
private theorem slice880 : Good 880 16 := page (by decide +kernel)
private theorem slice896 : Good 896 16 := page (by decide +kernel)
private theorem slice912 : Good 912 16 := page (by decide +kernel)
private theorem slice928 : Good 928 16 := page (by decide +kernel)
private theorem slice944 : Good 944 16 := page (by decide +kernel)
private theorem slice960 : Good 960 16 := page (by decide +kernel)
private theorem slice976 : Good 976 16 := page (by decide +kernel)
private theorem slice992 : Good 992 16 := page (by decide +kernel)
private theorem slice1008 : Good 1008 16 := page (by decide +kernel)

theorem complete : Good 512 512 := (join (join (join (join (join slice512 slice528) (join slice544 slice560)) (join (join slice576 slice592) (join slice608 slice624))) (join (join (join slice640 slice656) (join slice672 slice688)) (join (join slice704 slice720) (join slice736 slice752)))) (join (join (join (join slice768 slice784) (join slice800 slice816)) (join (join slice832 slice848) (join slice864 slice880))) (join (join (join slice896 slice912) (join slice928 slice944)) (join (join slice960 slice976) (join slice992 slice1008)))))
#print axioms complete
end CollatzConjecture.Row314Receiver6857PrimitivePage512
