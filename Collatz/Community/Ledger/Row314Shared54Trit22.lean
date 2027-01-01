import Collatz.Community.Ledger.Row314Shared54Grants22B00
import Collatz.Community.Ledger.Row314Shared54Grants22B01
import Collatz.Community.Ledger.Row314Shared54Grants22B02
import Collatz.Community.Ledger.Row314Shared54Grants22B03
import Collatz.Community.Ledger.Row314Shared54Grants22B04
import Collatz.Community.Ledger.Row314Shared54Grants22B05
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_3910_6561 : Span 3910 6561 := trits (r:=3910) (m:=6561) grant3673 grant3674 grant3675

theorem part_6097_6561 : Span 6097 6561 := trits (r:=6097) (m:=6561) grant3677 grant3678 grant3676

theorem part_1723_2187 : Span 1723 2187 := trits (r:=1723) (m:=2187) grant5667 part_3910_6561 part_6097_6561

theorem part_265_729 : Span 265 729 := trits (r:=265) (m:=729) grant3671 grant3672 part_1723_2187

theorem part_22_243 : Span 22 243 := trits (r:=22) (m:=243) grant3680 part_265_729 grant3679

theorem part_832_2187 : Span 832 2187 := trits (r:=832) (m:=2187) grant3684 grant3682 grant3683

theorem part_103_729 : Span 103 729 := trits (r:=103) (m:=729) grant3681 part_832_2187 grant3685

theorem part_346_729 : Span 346 729 := trits (r:=346) (m:=729) grant3687 grant3688 grant3686

theorem part_1318_6561 : Span 1318 6561 := trits (r:=1318) (m:=6561) grant3692 grant3691 grant5751

theorem part_1318_2187 : Span 1318 2187 := trits (r:=1318) (m:=2187) part_1318_6561 grant3689 grant3690

theorem part_2047_2187 : Span 2047 2187 := trits (r:=2047) (m:=2187) grant3693 grant3694 grant3695

theorem part_589_729 : Span 589 729 := trits (r:=589) (m:=729) grant3696 part_1318_2187 part_2047_2187

theorem part_103_243 : Span 103 243 := trits (r:=103) (m:=243) part_103_729 part_346_729 part_589_729

theorem part_913_6561 : Span 913 6561 := trits (r:=913) (m:=6561) grant5420 grant5416 grant5409

theorem part_5287_6561 : Span 5287 6561 := trits (r:=5287) (m:=6561) grant5755 grant5421 grant5414

theorem part_913_2187 : Span 913 2187 := trits (r:=913) (m:=2187) part_913_6561 grant5406 part_5287_6561

theorem part_1642_6561 : Span 1642 6561 := trits (r:=1642) (m:=6561) grant3667 grant3665 grant3666

theorem part_1642_2187 : Span 1642 2187 := trits (r:=1642) (m:=2187) part_1642_6561 grant3668 grant3669

theorem part_184_729 : Span 184 729 := trits (r:=184) (m:=729) grant3670 part_913_2187 part_1642_2187

theorem part_427_729 : Span 427 729 := trits (r:=427) (m:=729) grant3628 grant3629 grant3630

theorem part_15979_19683 : Span 15979 19683 := trits (r:=15979) (m:=19683) grant3648 grant3646 grant3647

theorem part_2857_6561 : Span 2857 6561 := trits (r:=2857) (m:=6561) grant5833 grant3645 part_15979_19683

theorem part_670_2187 : Span 670 2187 := trits (r:=670) (m:=2187) grant3644 part_2857_6561 grant3649

theorem part_1399_19683 : Span 1399 19683 := trits (r:=1399) (m:=19683) grant3655 grant3656 grant3657

theorem part_1399_6561 : Span 1399 6561 := trits (r:=1399) (m:=6561) part_1399_19683 grant3653 grant3654

theorem part_10147_19683 : Span 10147 19683 := trits (r:=10147) (m:=19683) grant3659 grant3660 grant3661

theorem part_16708_19683 : Span 16708 19683 := trits (r:=16708) (m:=19683) grant3663 grant3664 grant3662

theorem part_3586_6561 : Span 3586 6561 := trits (r:=3586) (m:=6561) grant3658 part_10147_19683 part_16708_19683

theorem part_5773_6561 : Span 5773 6561 := trits (r:=5773) (m:=6561) grant3652 grant3650 grant3651

theorem part_1399_2187 : Span 1399 2187 := trits (r:=1399) (m:=2187) part_1399_6561 part_3586_6561 part_5773_6561

theorem part_2128_6561 : Span 2128 6561 := trits (r:=2128) (m:=6561) grant3632 grant3633 grant3631

theorem part_6502_19683 : Span 6502 19683 := trits (r:=6502) (m:=19683) grant3635 grant3636 grant3637

theorem part_13063_19683 : Span 13063 19683 := trits (r:=13063) (m:=19683) grant3639 grant3640 grant3638

theorem part_19624_19683 : Span 19624 19683 := trits (r:=19624) (m:=19683) grant3643 grant3641 grant3642

theorem part_6502_6561 : Span 6502 6561 := trits (r:=6502) (m:=6561) part_6502_19683 part_13063_19683 part_19624_19683

theorem part_2128_2187 : Span 2128 2187 := trits (r:=2128) (m:=2187) part_2128_6561 grant3634 part_6502_6561

theorem part_670_729 : Span 670 729 := trits (r:=670) (m:=729) part_670_2187 part_1399_2187 part_2128_2187

theorem part_184_243 : Span 184 243 := trits (r:=184) (m:=243) part_184_729 part_427_729 part_670_729

theorem part_22_81 : Span 22 81 := trits (r:=22) (m:=81) part_22_243 part_103_243 part_184_243

theorem part_49_6561 : Span 49 6561 := trits (r:=49) (m:=6561) grant3759 grant3760 grant3758

theorem part_2236_6561 : Span 2236 6561 := trits (r:=2236) (m:=6561) grant5893 grant5800 grant5750

theorem part_49_2187 : Span 49 2187 := trits (r:=49) (m:=2187) part_49_6561 part_2236_6561 grant3757

theorem part_778_19683 : Span 778 19683 := trits (r:=778) (m:=19683) grant3769 grant3770 grant3771

theorem part_778_6561 : Span 778 6561 := trits (r:=778) (m:=6561) part_778_19683 grant3767 grant3768

theorem part_5152_19683 : Span 5152 19683 := trits (r:=5152) (m:=19683) grant3764 grant3765 grant3766

theorem part_5152_6561 : Span 5152 6561 := trits (r:=5152) (m:=6561) part_5152_19683 grant3762 grant3763

theorem part_778_2187 : Span 778 2187 := trits (r:=778) (m:=2187) part_778_6561 grant3761 part_5152_6561

theorem part_19003_19683 : Span 19003 19683 := trits (r:=19003) (m:=19683) grant3750 grant3751 grant3752

theorem part_5881_6561 : Span 5881 6561 := trits (r:=5881) (m:=6561) grant3753 grant3754 part_19003_19683

theorem part_1507_2187 : Span 1507 2187 := trits (r:=1507) (m:=2187) grant3755 grant3756 part_5881_6561

theorem part_49_729 : Span 49 729 := trits (r:=49) (m:=729) part_49_2187 part_778_2187 part_1507_2187

theorem part_1750_6561 : Span 1750 6561 := trits (r:=1750) (m:=6561) grant3777 grant5851 grant3778

theorem part_3937_6561 : Span 3937 6561 := trits (r:=3937) (m:=6561) grant3775 grant3773 grant3774

theorem part_1750_2187 : Span 1750 2187 := trits (r:=1750) (m:=2187) part_1750_6561 part_3937_6561 grant3776

theorem part_292_729 : Span 292 729 := trits (r:=292) (m:=729) grant3779 grant3772 part_1750_2187

theorem part_535_2187 : Span 535 2187 := trits (r:=535) (m:=2187) grant3781 grant3782 grant3780

theorem part_1264_2187 : Span 1264 2187 := trits (r:=1264) (m:=2187) grant5571 grant3783 grant5691

theorem part_535_729 : Span 535 729 := trits (r:=535) (m:=729) part_535_2187 part_1264_2187 grant3784

theorem part_49_243 : Span 49 243 := trits (r:=49) (m:=243) part_49_729 part_292_729 part_535_729

theorem part_130_2187 : Span 130 2187 := trits (r:=130) (m:=2187) grant3718 grant3719 grant5574

theorem part_859_2187 : Span 859 2187 := trits (r:=859) (m:=2187) grant3716 grant3714 grant3715

theorem part_130_729 : Span 130 729 := trits (r:=130) (m:=729) part_130_2187 part_859_2187 grant3717

theorem part_13495_19683 : Span 13495 19683 := trits (r:=13495) (m:=19683) grant3711 grant3709 grant3710

theorem part_373_6561 : Span 373 6561 := trits (r:=373) (m:=6561) grant3708 grant5825 part_13495_19683

theorem part_9121_19683 : Span 9121 19683 := trits (r:=9121) (m:=19683) grant3701 grant3702 grant3703

theorem part_2560_6561 : Span 2560 6561 := trits (r:=2560) (m:=6561) grant3705 part_9121_19683 grant3704

theorem part_4747_6561 : Span 4747 6561 := trits (r:=4747) (m:=6561) grant3706 grant3707 grant5738

theorem part_373_2187 : Span 373 2187 := trits (r:=373) (m:=2187) part_373_6561 part_2560_6561 part_4747_6561

theorem part_1831_6561 : Span 1831 6561 := trits (r:=1831) (m:=6561) grant3698 grant3699 grant3700

theorem part_1831_2187 : Span 1831 2187 := trits (r:=1831) (m:=2187) part_1831_6561 grant5696 grant3697

theorem part_373_729 : Span 373 729 := trits (r:=373) (m:=729) part_373_2187 grant3712 part_1831_2187

theorem part_130_243 : Span 130 243 := trits (r:=130) (m:=243) part_130_729 part_373_729 grant3713

theorem part_1669_6561 : Span 1669 6561 := trits (r:=1669) (m:=6561) grant3721 grant5883 grant3720

theorem part_3856_6561 : Span 3856 6561 := trits (r:=3856) (m:=6561) grant3724 grant3722 grant3723

theorem part_1669_2187 : Span 1669 2187 := trits (r:=1669) (m:=2187) part_1669_6561 part_3856_6561 grant3725

theorem part_211_729 : Span 211 729 := trits (r:=211) (m:=729) grant5511 grant3726 part_1669_2187

theorem part_697_6561 : Span 697 6561 := trits (r:=697) (m:=6561) grant3728 grant3729 grant3730

theorem part_11632_19683 : Span 11632 19683 := trits (r:=11632) (m:=19683) grant3732 grant3733 grant3734

theorem part_18193_19683 : Span 18193 19683 := trits (r:=18193) (m:=19683) grant3736 grant3737 grant3735

theorem part_5071_6561 : Span 5071 6561 := trits (r:=5071) (m:=6561) grant3738 part_11632_19683 part_18193_19683

theorem part_697_2187 : Span 697 2187 := trits (r:=697) (m:=2187) part_697_6561 grant3731 part_5071_6561

theorem part_1426_6561 : Span 1426 6561 := trits (r:=1426) (m:=6561) grant3744 grant3745 grant3743

theorem part_3613_6561 : Span 3613 6561 := trits (r:=3613) (m:=6561) grant3748 grant3746 grant3747

theorem part_5800_19683 : Span 5800 19683 := trits (r:=5800) (m:=19683) grant3741 grant3742 grant3740

theorem part_5800_6561 : Span 5800 6561 := trits (r:=5800) (m:=6561) part_5800_19683 grant5909 grant3739

theorem part_1426_2187 : Span 1426 2187 := trits (r:=1426) (m:=2187) part_1426_6561 part_3613_6561 part_5800_6561

theorem part_697_729 : Span 697 729 := trits (r:=697) (m:=729) part_697_2187 part_1426_2187 grant3749

theorem part_211_243 : Span 211 243 := trits (r:=211) (m:=243) part_211_729 grant3727 part_697_729

theorem part_49_81 : Span 49 81 := trits (r:=49) (m:=81) part_49_243 part_130_243 part_211_243

theorem part_76_729 : Span 76 729 := trits (r:=76) (m:=729) grant3798 grant3799 grant3800

theorem part_4693_6561 : Span 4693 6561 := trits (r:=4693) (m:=6561) grant3795 grant3793 grant3794

theorem part_319_2187 : Span 319 2187 := trits (r:=319) (m:=2187) grant3796 grant3792 part_4693_6561

theorem part_3235_6561 : Span 3235 6561 := trits (r:=3235) (m:=6561) grant3787 grant3786 grant5850

theorem part_1048_2187 : Span 1048 2187 := trits (r:=1048) (m:=2187) grant5650 part_3235_6561 grant3785

theorem part_3964_6561 : Span 3964 6561 := trits (r:=3964) (m:=6561) grant3788 grant3789 grant5997

theorem part_1777_2187 : Span 1777 2187 := trits (r:=1777) (m:=2187) grant3791 part_3964_6561 grant3790

theorem part_319_729 : Span 319 729 := trits (r:=319) (m:=729) part_319_2187 part_1048_2187 part_1777_2187

theorem part_76_243 : Span 76 243 := trits (r:=76) (m:=243) part_76_729 part_319_729 grant3797

theorem part_643_19683 : Span 643 19683 := trits (r:=643) (m:=19683) grant3810 grant3811 grant3812

theorem part_643_6561 : Span 643 6561 := trits (r:=643) (m:=6561) part_643_19683 grant3808 grant3809

theorem part_15952_19683 : Span 15952 19683 := trits (r:=15952) (m:=19683) grant3816 grant3817 grant3815

theorem part_2830_6561 : Span 2830 6561 := trits (r:=2830) (m:=6561) grant3813 grant3814 part_15952_19683

theorem part_643_2187 : Span 643 2187 := trits (r:=643) (m:=2187) part_643_6561 part_2830_6561 grant3818

theorem part_1372_6561 : Span 1372 6561 := trits (r:=1372) (m:=6561) grant3819 grant3820 grant3821

theorem part_1372_2187 : Span 1372 2187 := trits (r:=1372) (m:=2187) part_1372_6561 grant3822 grant5613

theorem part_2101_19683 : Span 2101 19683 := trits (r:=2101) (m:=19683) grant3806 grant3804 grant3805

theorem part_2101_6561 : Span 2101 6561 := trits (r:=2101) (m:=6561) part_2101_19683 grant3802 grant3803

theorem part_2101_2187 : Span 2101 2187 := trits (r:=2101) (m:=2187) part_2101_6561 grant5600 grant3807

theorem part_643_729 : Span 643 729 := trits (r:=643) (m:=729) part_643_2187 part_1372_2187 part_2101_2187

theorem part_157_243 : Span 157 243 := trits (r:=157) (m:=243) grant3801 grant5456 part_643_729

theorem part_238_243 : Span 238 243 := trits (r:=238) (m:=243) grant5445 grant3824 grant3823

theorem part_76_81 : Span 76 81 := trits (r:=76) (m:=81) part_76_243 part_157_243 part_238_243

theorem part_22_27 : Span 22 27 := trits (r:=22) (m:=27) part_22_81 part_49_81 part_76_81

end CollatzConjecture.Row314Shared54Coupons
