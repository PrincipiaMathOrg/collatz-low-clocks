import Collatz.Community.Ledger.Row314Shared54Grants03B00
import Collatz.Community.Ledger.Row314Shared54Grants03B01
import Collatz.Community.Ledger.Row314Shared54Grants03B02
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_2190_6561 : Span 2190 6561 := trits (r:=2190) (m:=6561) grant3531 grant3532 grant3533

theorem part_3_2187 : Span 3 2187 := trits (r:=3) (m:=2187) grant3535 part_2190_6561 grant3534

theorem part_2919_19683 : Span 2919 19683 := trits (r:=2919) (m:=19683) grant3538 grant3539 grant3540

theorem part_9480_19683 : Span 9480 19683 := trits (r:=9480) (m:=19683) grant3542 grant3543 grant3541

theorem part_2919_6561 : Span 2919 6561 := trits (r:=2919) (m:=6561) part_2919_19683 part_9480_19683 grant3537

theorem part_732_2187 : Span 732 2187 := trits (r:=732) (m:=2187) grant3536 part_2919_6561 grant3544

theorem part_3_729 : Span 3 729 := trits (r:=3) (m:=729) part_3_2187 part_732_2187 grant3530

theorem part_3_243 : Span 3 243 := trits (r:=3) (m:=243) part_3_729 grant3545 grant3529

theorem part_3_81 : Span 3 81 := trits (r:=3) (m:=81) part_3_243 grant3546 grant5444

theorem part_2946_6561 : Span 2946 6561 := trits (r:=2946) (m:=6561) grant3562 grant5907 grant3563

theorem part_759_2187 : Span 759 2187 := trits (r:=759) (m:=2187) grant3561 part_2946_6561 grant3564

theorem part_5862_19683 : Span 5862 19683 := trits (r:=5862) (m:=19683) grant3567 grant3565 grant3566

theorem part_12423_19683 : Span 12423 19683 := trits (r:=12423) (m:=19683) grant3568 grant3569 grant3570

theorem part_5862_6561 : Span 5862 6561 := trits (r:=5862) (m:=6561) part_5862_19683 part_12423_19683 grant3571

theorem part_1488_2187 : Span 1488 2187 := trits (r:=1488) (m:=2187) grant3572 grant3573 part_5862_6561

theorem part_30_729 : Span 30 729 := trits (r:=30) (m:=729) grant3560 part_759_2187 part_1488_2187

theorem part_273_2187 : Span 273 2187 := trits (r:=273) (m:=2187) grant3557 grant3558 grant3559

theorem part_17040_19683 : Span 17040 19683 := trits (r:=17040) (m:=19683) grant3551 grant3552 grant3553

theorem part_3918_6561 : Span 3918 6561 := trits (r:=3918) (m:=6561) grant3554 grant3555 part_17040_19683

theorem part_1731_2187 : Span 1731 2187 := trits (r:=1731) (m:=2187) grant3550 part_3918_6561 grant3556

theorem part_273_729 : Span 273 729 := trits (r:=273) (m:=729) part_273_2187 grant3549 part_1731_2187

theorem part_30_243 : Span 30 243 := trits (r:=30) (m:=243) part_30_729 part_273_729 grant5458

theorem part_30_81 : Span 30 81 := trits (r:=30) (m:=81) part_30_243 grant3547 grant3548

theorem part_57_2187 : Span 57 2187 := trits (r:=57) (m:=2187) grant3576 grant3574 grant3575

theorem part_786_6561 : Span 786 6561 := trits (r:=786) (m:=6561) grant3578 grant3579 grant3577

theorem part_2973_6561 : Span 2973 6561 := trits (r:=2973) (m:=6561) grant3581 grant5906 grant3580

theorem part_786_2187 : Span 786 2187 := trits (r:=786) (m:=2187) part_786_6561 part_2973_6561 grant5672

theorem part_1515_2187 : Span 1515 2187 := trits (r:=1515) (m:=2187) grant5668 grant5579 grant3582

theorem part_57_729 : Span 57 729 := trits (r:=57) (m:=729) part_57_2187 part_786_2187 part_1515_2187

theorem part_4674_6561 : Span 4674 6561 := trits (r:=4674) (m:=6561) grant5752 grant3587 grant3586

theorem part_300_2187 : Span 300 2187 := trits (r:=300) (m:=2187) grant3584 grant3585 part_4674_6561

theorem part_300_729 : Span 300 729 := trits (r:=300) (m:=729) part_300_2187 grant3588 grant3583

theorem part_57_243 : Span 57 243 := trits (r:=57) (m:=243) part_57_729 part_300_729 grant5451

theorem part_867_6561 : Span 867 6561 := trits (r:=867) (m:=6561) grant3616 grant3617 grant3618

theorem part_867_2187 : Span 867 2187 := trits (r:=867) (m:=2187) part_867_6561 grant3614 grant3615

theorem part_138_729 : Span 138 729 := trits (r:=138) (m:=729) grant3613 part_867_2187 grant3612

theorem part_2568_6561 : Span 2568 6561 := trits (r:=2568) (m:=6561) grant3590 grant3591 grant3592

theorem part_4755_19683 : Span 4755 19683 := trits (r:=4755) (m:=19683) grant3598 grant3596 grant3597

theorem part_17877_19683 : Span 17877 19683 := trits (r:=17877) (m:=19683) grant3595 grant3593 grant3594

theorem part_4755_6561 : Span 4755 6561 := trits (r:=4755) (m:=6561) part_4755_19683 grant3599 part_17877_19683

theorem part_381_2187 : Span 381 2187 := trits (r:=381) (m:=2187) grant3589 part_2568_6561 part_4755_6561

theorem part_1110_2187 : Span 1110 2187 := trits (r:=1110) (m:=2187) grant3601 grant3602 grant3600

theorem part_381_729 : Span 381 729 := trits (r:=381) (m:=729) part_381_2187 part_1110_2187 grant3603

theorem part_624_2187 : Span 624 2187 := trits (r:=624) (m:=2187) grant3608 grant3609 grant3607

theorem part_1353_2187 : Span 1353 2187 := trits (r:=1353) (m:=2187) grant3611 grant3610 grant5563

theorem part_2082_2187 : Span 2082 2187 := trits (r:=2082) (m:=2187) grant3605 grant3606 grant3604

theorem part_624_729 : Span 624 729 := trits (r:=624) (m:=729) part_624_2187 part_1353_2187 part_2082_2187

theorem part_138_243 : Span 138 243 := trits (r:=138) (m:=243) part_138_729 part_381_729 part_624_729

theorem part_219_2187 : Span 219 2187 := trits (r:=219) (m:=2187) grant3620 grant3621 grant3619

theorem part_948_2187 : Span 948 2187 := trits (r:=948) (m:=2187) grant3624 grant3622 grant3623

theorem part_219_729 : Span 219 729 := trits (r:=219) (m:=729) part_219_2187 part_948_2187 grant3625

theorem part_219_243 : Span 219 243 := trits (r:=219) (m:=243) part_219_729 grant3626 grant3627

theorem part_57_81 : Span 57 81 := trits (r:=57) (m:=81) part_57_243 part_138_243 part_219_243

theorem part_3_27 : Span 3 27 := trits (r:=3) (m:=27) part_3_81 part_30_81 part_57_81

end CollatzConjecture.Row314Shared54Coupons
