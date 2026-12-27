import Collatz.Community.Ledger.Row314Shared54Grants04B00
import Collatz.Community.Ledger.Row314Shared54Grants04B01
import Collatz.Community.Ledger.Row314Shared54Grants04B02
import Collatz.Community.Ledger.Row314Shared54Grants04B03
import Collatz.Community.Ledger.Row314Shared54Grants04B04
import Collatz.Community.Ledger.Row314Shared54Grants04B05
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_4_243 : Span 4 243 := trits (r:=4) (m:=243) grant5450 grant3853 grant3854

theorem part_6889_19683 : Span 6889 19683 := trits (r:=6889) (m:=19683) grant3881 grant3882 grant3880

theorem part_328_6561 : Span 328 6561 := trits (r:=328) (m:=6561) grant3879 part_6889_19683 grant3883

theorem part_328_2187 : Span 328 2187 := trits (r:=328) (m:=2187) part_328_6561 grant3884 grant3878

theorem part_1057_2187 : Span 1057 2187 := trits (r:=1057) (m:=2187) grant3887 grant3885 grant3886

theorem part_14908_19683 : Span 14908 19683 := trits (r:=14908) (m:=19683) grant3873 grant3874 grant3872

theorem part_1786_6561 : Span 1786 6561 := trits (r:=1786) (m:=6561) grant3871 grant5864 part_14908_19683

theorem part_3973_6561 : Span 3973 6561 := trits (r:=3973) (m:=6561) grant3876 grant3877 grant3875

theorem part_6160_19683 : Span 6160 19683 := trits (r:=6160) (m:=19683) grant3864 grant3862 grant3863

theorem part_12721_19683 : Span 12721 19683 := trits (r:=12721) (m:=19683) grant3865 grant3866 grant3867

theorem part_19282_19683 : Span 19282 19683 := trits (r:=19282) (m:=19683) grant3869 grant3870 grant3868

theorem part_6160_6561 : Span 6160 6561 := trits (r:=6160) (m:=6561) part_6160_19683 part_12721_19683 part_19282_19683

theorem part_1786_2187 : Span 1786 2187 := trits (r:=1786) (m:=2187) part_1786_6561 part_3973_6561 part_6160_6561

theorem part_328_729 : Span 328 729 := trits (r:=328) (m:=729) part_328_2187 part_1057_2187 part_1786_2187

theorem part_1300_2187 : Span 1300 2187 := trits (r:=1300) (m:=2187) grant5622 grant3857 grant3856

theorem part_4216_6561 : Span 4216 6561 := trits (r:=4216) (m:=6561) grant3858 grant5996 grant5818

theorem part_2029_2187 : Span 2029 2187 := trits (r:=2029) (m:=2187) grant3860 part_4216_6561 grant3859

theorem part_571_729 : Span 571 729 := trits (r:=571) (m:=729) grant3855 part_1300_2187 part_2029_2187

theorem part_85_243 : Span 85 243 := trits (r:=85) (m:=243) grant3861 part_328_729 part_571_729

theorem part_4540_6561 : Span 4540 6561 := trits (r:=4540) (m:=6561) grant3833 grant3834 grant3835

theorem part_166_2187 : Span 166 2187 := trits (r:=166) (m:=2187) grant3836 grant3832 part_4540_6561

theorem part_16204_19683 : Span 16204 19683 := trits (r:=16204) (m:=19683) grant3830 grant3828 grant3829

theorem part_3082_6561 : Span 3082 6561 := trits (r:=3082) (m:=6561) grant5903 grant3827 part_16204_19683

theorem part_895_2187 : Span 895 2187 := trits (r:=895) (m:=2187) grant3826 part_3082_6561 grant3825

theorem part_1624_2187 : Span 1624 2187 := trits (r:=1624) (m:=2187) grant5666 grant3831 grant5586

theorem part_166_729 : Span 166 729 := trits (r:=166) (m:=729) part_166_2187 part_895_2187 part_1624_2187

theorem part_409_2187 : Span 409 2187 := trits (r:=409) (m:=2187) grant5689 grant5643 grant3837

theorem part_1138_2187 : Span 1138 2187 := trits (r:=1138) (m:=2187) grant5726 grant3838 grant3839

theorem part_1867_6561 : Span 1867 6561 := trits (r:=1867) (m:=6561) grant3840 grant3841 grant3842

theorem part_4054_6561 : Span 4054 6561 := trits (r:=4054) (m:=6561) grant3844 grant3845 grant3843

theorem part_1867_2187 : Span 1867 2187 := trits (r:=1867) (m:=2187) part_1867_6561 part_4054_6561 grant3846

theorem part_409_729 : Span 409 729 := trits (r:=409) (m:=729) part_409_2187 part_1138_2187 part_1867_2187

theorem part_2110_6561 : Span 2110 6561 := trits (r:=2110) (m:=6561) grant3850 grant3848 grant3849

theorem part_2110_2187 : Span 2110 2187 := trits (r:=2110) (m:=2187) part_2110_6561 grant3847 grant5575

theorem part_652_729 : Span 652 729 := trits (r:=652) (m:=729) grant3851 grant3852 part_2110_2187

theorem part_166_243 : Span 166 243 := trits (r:=166) (m:=243) part_166_729 part_409_729 part_652_729

theorem part_4_81 : Span 4 81 := trits (r:=4) (m:=81) part_4_243 part_85_243 part_166_243

theorem part_5377_19683 : Span 5377 19683 := trits (r:=5377) (m:=19683) grant3949 grant3950 grant3948

theorem part_5377_6561 : Span 5377 6561 := trits (r:=5377) (m:=6561) part_5377_19683 grant3951 grant3952

theorem part_1003_2187 : Span 1003 2187 := trits (r:=1003) (m:=2187) grant3947 grant5651 part_5377_6561

theorem part_3919_6561 : Span 3919 6561 := trits (r:=3919) (m:=6561) grant5753 grant3954 grant3955

theorem part_1732_2187 : Span 1732 2187 := trits (r:=1732) (m:=2187) grant3953 part_3919_6561 grant5669

theorem part_274_729 : Span 274 729 := trits (r:=274) (m:=729) grant3956 part_1003_2187 part_1732_2187

theorem part_31_243 : Span 31 243 := trits (r:=31) (m:=243) grant3946 part_274_729 grant3945

theorem part_3271_19683 : Span 3271 19683 := trits (r:=3271) (m:=19683) grant3896 grant3897 grant3895

theorem part_9832_19683 : Span 9832 19683 := trits (r:=9832) (m:=19683) grant3891 grant3892 grant3893

theorem part_3271_6561 : Span 3271 6561 := trits (r:=3271) (m:=6561) part_3271_19683 part_9832_19683 grant3894

theorem part_1084_2187 : Span 1084 2187 := trits (r:=1084) (m:=2187) grant3899 part_3271_6561 grant3898

theorem part_355_729 : Span 355 729 := trits (r:=355) (m:=729) grant3890 part_1084_2187 grant3889

theorem part_598_19683 : Span 598 19683 := trits (r:=598) (m:=19683) grant3915 grant3916 grant3917

theorem part_598_6561 : Span 598 6561 := trits (r:=598) (m:=6561) part_598_19683 grant3918 grant3914

theorem part_4972_6561 : Span 4972 6561 := trits (r:=4972) (m:=6561) grant3912 grant3913 grant3911

theorem part_598_2187 : Span 598 2187 := trits (r:=598) (m:=2187) part_598_6561 grant3910 part_4972_6561

theorem part_1327_6561 : Span 1327 6561 := trits (r:=1327) (m:=6561) grant3901 grant3902 grant3903

theorem part_3514_6561 : Span 3514 6561 := trits (r:=3514) (m:=6561) grant5779 grant5858 grant3904

theorem part_1327_2187 : Span 1327 2187 := trits (r:=1327) (m:=2187) part_1327_6561 part_3514_6561 grant3900

theorem part_4243_6561 : Span 4243 6561 := trits (r:=4243) (m:=6561) grant3905 grant5826 grant3906

theorem part_6430_6561 : Span 6430 6561 := trits (r:=6430) (m:=6561) grant3908 grant5886 grant3907

theorem part_2056_2187 : Span 2056 2187 := trits (r:=2056) (m:=2187) grant3909 part_4243_6561 part_6430_6561

theorem part_598_729 : Span 598 729 := trits (r:=598) (m:=729) part_598_2187 part_1327_2187 part_2056_2187

theorem part_112_243 : Span 112 243 := trits (r:=112) (m:=243) grant3888 part_355_729 part_598_729

theorem part_193_19683 : Span 193 19683 := trits (r:=193) (m:=19683) grant3932 grant3930 grant3931

theorem part_193_6561 : Span 193 6561 := trits (r:=193) (m:=6561) part_193_19683 grant3928 grant3929

theorem part_4567_6561 : Span 4567 6561 := trits (r:=4567) (m:=6561) grant3927 grant3925 grant3926

theorem part_193_2187 : Span 193 2187 := trits (r:=193) (m:=2187) part_193_6561 grant3924 part_4567_6561

theorem part_922_19683 : Span 922 19683 := trits (r:=922) (m:=19683) grant3936 grant3934 grant3935

theorem part_922_6561 : Span 922 6561 := trits (r:=922) (m:=6561) part_922_19683 grant3937 grant3933

theorem part_5296_19683 : Span 5296 19683 := trits (r:=5296) (m:=19683) grant3941 grant3939 grant3940

theorem part_5296_6561 : Span 5296 6561 := trits (r:=5296) (m:=6561) part_5296_19683 grant3942 grant3943

theorem part_922_2187 : Span 922 2187 := trits (r:=922) (m:=2187) part_922_6561 grant3938 part_5296_6561

theorem part_193_729 : Span 193 729 := trits (r:=193) (m:=729) part_193_2187 part_922_2187 grant3923

theorem part_1408_2187 : Span 1408 2187 := trits (r:=1408) (m:=2187) grant3921 grant3922 grant5558

theorem part_679_729 : Span 679 729 := trits (r:=679) (m:=729) grant3920 part_1408_2187 grant3919

theorem part_193_243 : Span 193 243 := trits (r:=193) (m:=243) part_193_729 grant3944 part_679_729

theorem part_31_81 : Span 31 81 := trits (r:=31) (m:=81) part_31_243 part_112_243 part_193_243

theorem part_58_6561 : Span 58 6561 := trits (r:=58) (m:=6561) grant5846 grant5780 grant5896

theorem part_58_2187 : Span 58 2187 := trits (r:=58) (m:=2187) part_58_6561 grant3957 grant3958

theorem part_58_729 : Span 58 729 := trits (r:=58) (m:=729) part_58_2187 grant5481 grant5516

theorem part_3217_19683 : Span 3217 19683 := trits (r:=3217) (m:=19683) grant3961 grant3962 grant3963

theorem part_3217_6561 : Span 3217 6561 := trits (r:=3217) (m:=6561) part_3217_19683 grant3964 grant3960

theorem part_1030_2187 : Span 1030 2187 := trits (r:=1030) (m:=2187) grant3959 part_3217_6561 grant3965

theorem part_301_729 : Span 301 729 := trits (r:=301) (m:=729) grant5535 part_1030_2187 grant3966

theorem part_58_243 : Span 58 243 := trits (r:=58) (m:=243) part_58_729 part_301_729 grant3967

theorem part_139_6561 : Span 139 6561 := trits (r:=139) (m:=6561) grant4007 grant4008 grant4006

theorem part_139_2187 : Span 139 2187 := trits (r:=139) (m:=2187) part_139_6561 grant4004 grant4005

theorem part_868_19683 : Span 868 19683 := trits (r:=868) (m:=19683) grant3993 grant3994 grant3992

theorem part_7429_19683 : Span 7429 19683 := trits (r:=7429) (m:=19683) grant3997 grant3995 grant3996

theorem part_868_6561 : Span 868 6561 := trits (r:=868) (m:=6561) part_868_19683 part_7429_19683 grant3998

theorem part_3055_6561 : Span 3055 6561 := trits (r:=3055) (m:=6561) grant4000 grant4001 grant3999

theorem part_18364_19683 : Span 18364 19683 := trits (r:=18364) (m:=19683) grant3989 grant3990 grant3991

theorem part_5242_6561 : Span 5242 6561 := trits (r:=5242) (m:=6561) grant3987 grant3988 part_18364_19683

theorem part_868_2187 : Span 868 2187 := trits (r:=868) (m:=2187) part_868_6561 part_3055_6561 part_5242_6561

theorem part_1597_2187 : Span 1597 2187 := trits (r:=1597) (m:=2187) grant5670 grant4002 grant4003

theorem part_139_729 : Span 139 729 := trits (r:=139) (m:=729) part_139_2187 part_868_2187 part_1597_2187

theorem part_382_729 : Span 382 729 := trits (r:=382) (m:=729) grant4009 grant4010 grant4011

theorem part_9373_19683 : Span 9373 19683 := trits (r:=9373) (m:=19683) grant3981 grant3982 grant3980

theorem part_2812_6561 : Span 2812 6561 := trits (r:=2812) (m:=6561) grant3984 part_9373_19683 grant3983

theorem part_625_2187 : Span 625 2187 := trits (r:=625) (m:=2187) grant3986 part_2812_6561 grant3985

theorem part_1354_2187 : Span 1354 2187 := trits (r:=1354) (m:=2187) grant3969 grant3970 grant3968

theorem part_4270_6561 : Span 4270 6561 := trits (r:=4270) (m:=6561) grant3973 grant3971 grant3972

theorem part_6457_19683 : Span 6457 19683 := trits (r:=6457) (m:=19683) grant3974 grant3975 grant3976

theorem part_6457_6561 : Span 6457 6561 := trits (r:=6457) (m:=6561) part_6457_19683 grant3977 grant3978

theorem part_2083_2187 : Span 2083 2187 := trits (r:=2083) (m:=2187) grant3979 part_4270_6561 part_6457_6561

theorem part_625_729 : Span 625 729 := trits (r:=625) (m:=729) part_625_2187 part_1354_2187 part_2083_2187

theorem part_139_243 : Span 139 243 := trits (r:=139) (m:=243) part_139_729 part_382_729 part_625_729

theorem part_220_243 : Span 220 243 := trits (r:=220) (m:=243) grant4014 grant4012 grant4013

theorem part_58_81 : Span 58 81 := trits (r:=58) (m:=81) part_58_243 part_139_243 part_220_243

theorem part_4_27 : Span 4 27 := trits (r:=4) (m:=27) part_4_81 part_31_81 part_58_81

end CollatzConjecture.Row314Shared54Coupons
