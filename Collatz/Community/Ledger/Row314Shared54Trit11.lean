import Collatz.Community.Ledger.Row314Shared54Grants11B00
import Collatz.Community.Ledger.Row314Shared54Grants11B01
import Collatz.Community.Ledger.Row314Shared54Grants11B02
import Collatz.Community.Ledger.Row314Shared54Grants11B03
import Collatz.Community.Ledger.Row314Shared54Grants11B04
import Collatz.Community.Ledger.Row314Shared54Grants11B05
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_2441_6561 : Span 2441 6561 := trits (r:=2441) (m:=6561) grant979 grant980 grant981

theorem part_254_2187 : Span 254 2187 := trits (r:=254) (m:=2187) grant978 part_2441_6561 grant977

theorem part_9731_19683 : Span 9731 19683 := trits (r:=9731) (m:=19683) grant983 grant984 grant982

theorem part_3170_6561 : Span 3170 6561 := trits (r:=3170) (m:=6561) grant986 part_9731_19683 grant985

theorem part_18479_19683 : Span 18479 19683 := trits (r:=18479) (m:=19683) grant989 grant990 grant991

theorem part_5357_6561 : Span 5357 6561 := trits (r:=5357) (m:=6561) grant987 grant988 part_18479_19683

theorem part_983_2187 : Span 983 2187 := trits (r:=983) (m:=2187) grant992 part_3170_6561 part_5357_6561

theorem part_254_729 : Span 254 729 := trits (r:=254) (m:=729) part_254_2187 part_983_2187 grant976

theorem part_1226_2187 : Span 1226 2187 := trits (r:=1226) (m:=2187) grant973 grant974 grant972

theorem part_497_729 : Span 497 729 := trits (r:=497) (m:=729) grant5480 part_1226_2187 grant5479

theorem part_11_243 : Span 11 243 := trits (r:=11) (m:=243) grant975 part_254_729 part_497_729

theorem part_92_19683 : Span 92 19683 := trits (r:=92) (m:=19683) grant908 grant909 grant910

theorem part_13214_19683 : Span 13214 19683 := trits (r:=13214) (m:=19683) grant905 grant906 grant907

theorem part_92_6561 : Span 92 6561 := trits (r:=92) (m:=6561) part_92_19683 grant904 part_13214_19683

theorem part_92_2187 : Span 92 2187 := trits (r:=92) (m:=2187) part_92_6561 grant902 grant903

theorem part_14672_19683 : Span 14672 19683 := trits (r:=14672) (m:=19683) grant900 grant898 grant899

theorem part_1550_6561 : Span 1550 6561 := trits (r:=1550) (m:=6561) grant901 grant897 part_14672_19683

theorem part_16859_19683 : Span 16859 19683 := trits (r:=16859) (m:=19683) grant891 grant892 grant890

theorem part_3737_6561 : Span 3737 6561 := trits (r:=3737) (m:=6561) grant5854 grant893 part_16859_19683

theorem part_5924_6561 : Span 5924 6561 := trits (r:=5924) (m:=6561) grant896 grant894 grant895

theorem part_1550_2187 : Span 1550 2187 := trits (r:=1550) (m:=2187) part_1550_6561 part_3737_6561 part_5924_6561

theorem part_92_729 : Span 92 729 := trits (r:=92) (m:=729) part_92_2187 grant889 part_1550_2187

theorem part_13700_19683 : Span 13700 19683 := trits (r:=13700) (m:=19683) grant915 grant916 grant917

theorem part_578_6561 : Span 578 6561 := trits (r:=578) (m:=6561) grant918 grant919 part_13700_19683

theorem part_4952_6561 : Span 4952 6561 := trits (r:=4952) (m:=6561) grant914 grant5776 grant5778

theorem part_578_2187 : Span 578 2187 := trits (r:=578) (m:=2187) part_578_6561 grant913 part_4952_6561

theorem part_3494_6561 : Span 3494 6561 := trits (r:=3494) (m:=6561) grant5774 grant922 grant921

theorem part_1307_2187 : Span 1307 2187 := trits (r:=1307) (m:=2187) grant920 part_3494_6561 grant923

theorem part_578_729 : Span 578 729 := trits (r:=578) (m:=729) part_578_2187 part_1307_2187 grant912

theorem part_92_243 : Span 92 243 := trits (r:=92) (m:=243) part_92_729 grant911 part_578_729

theorem part_173_729 : Span 173 729 := trits (r:=173) (m:=729) grant944 grant945 grant946

theorem part_2603_6561 : Span 2603 6561 := trits (r:=2603) (m:=6561) grant957 grant958 grant959

theorem part_416_2187 : Span 416 2187 := trits (r:=416) (m:=2187) grant956 part_2603_6561 grant960

theorem part_3332_19683 : Span 3332 19683 := trits (r:=3332) (m:=19683) grant966 grant967 grant968

theorem part_9893_19683 : Span 9893 19683 := trits (r:=9893) (m:=19683) grant970 grant971 grant969

theorem part_3332_6561 : Span 3332 6561 := trits (r:=3332) (m:=6561) part_3332_19683 part_9893_19683 grant965

theorem part_5519_6561 : Span 5519 6561 := trits (r:=5519) (m:=6561) grant961 grant962 grant963

theorem part_1145_2187 : Span 1145 2187 := trits (r:=1145) (m:=2187) grant964 part_3332_6561 part_5519_6561

theorem part_1874_19683 : Span 1874 19683 := trits (r:=1874) (m:=19683) grant950 grant951 grant949

theorem part_1874_6561 : Span 1874 6561 := trits (r:=1874) (m:=6561) part_1874_19683 grant947 grant948

theorem part_4061_6561 : Span 4061 6561 := trits (r:=4061) (m:=6561) grant952 grant953 grant954

theorem part_1874_2187 : Span 1874 2187 := trits (r:=1874) (m:=2187) part_1874_6561 part_4061_6561 grant955

theorem part_416_729 : Span 416 729 := trits (r:=416) (m:=729) part_416_2187 part_1145_2187 part_1874_2187

theorem part_659_2187 : Span 659 2187 := trits (r:=659) (m:=2187) grant925 grant5723 grant924

theorem part_7949_19683 : Span 7949 19683 := trits (r:=7949) (m:=19683) grant927 grant928 grant929

theorem part_1388_6561 : Span 1388 6561 := trits (r:=1388) (m:=6561) grant926 part_7949_19683 grant930

theorem part_3575_6561 : Span 3575 6561 := trits (r:=3575) (m:=6561) grant932 grant933 grant931

theorem part_1388_2187 : Span 1388 2187 := trits (r:=1388) (m:=2187) part_1388_6561 part_3575_6561 grant934

theorem part_15239_19683 : Span 15239 19683 := trits (r:=15239) (m:=19683) grant937 grant938 grant936

theorem part_2117_6561 : Span 2117 6561 := trits (r:=2117) (m:=6561) grant939 grant940 part_15239_19683

theorem part_4304_6561 : Span 4304 6561 := trits (r:=4304) (m:=6561) grant943 grant941 grant942

theorem part_2117_2187 : Span 2117 2187 := trits (r:=2117) (m:=2187) part_2117_6561 part_4304_6561 grant935

theorem part_659_729 : Span 659 729 := trits (r:=659) (m:=729) part_659_2187 part_1388_2187 part_2117_2187

theorem part_173_243 : Span 173 243 := trits (r:=173) (m:=243) part_173_729 part_416_729 part_659_729

theorem part_11_81 : Span 11 81 := trits (r:=11) (m:=81) part_11_243 part_92_243 part_173_243

theorem part_4412_6561 : Span 4412 6561 := trits (r:=4412) (m:=6561) grant809 grant810 grant808

theorem part_38_2187 : Span 38 2187 := trits (r:=38) (m:=2187) grant806 grant807 part_4412_6561

theorem part_2954_19683 : Span 2954 19683 := trits (r:=2954) (m:=19683) grant5310 grant5311 grant5312

theorem part_16076_19683 : Span 16076 19683 := trits (r:=16076) (m:=19683) grant5308 grant5309 grant5912

theorem part_2954_6561 : Span 2954 6561 := trits (r:=2954) (m:=6561) part_2954_19683 grant5313 part_16076_19683

theorem part_767_2187 : Span 767 2187 := trits (r:=767) (m:=2187) grant5307 part_2954_6561 grant5616

theorem part_1496_19683 : Span 1496 19683 := trits (r:=1496) (m:=19683) grant819 grant820 grant818

theorem part_8057_19683 : Span 8057 19683 := trits (r:=8057) (m:=19683) grant823 grant821 grant822

theorem part_14618_19683 : Span 14618 19683 := trits (r:=14618) (m:=19683) grant816 grant817 grant815

theorem part_1496_6561 : Span 1496 6561 := trits (r:=1496) (m:=6561) part_1496_19683 part_8057_19683 part_14618_19683

theorem part_3683_6561 : Span 3683 6561 := trits (r:=3683) (m:=6561) grant811 grant812 grant813

theorem part_1496_2187 : Span 1496 2187 := trits (r:=1496) (m:=2187) part_1496_6561 part_3683_6561 grant814

theorem part_38_729 : Span 38 729 := trits (r:=38) (m:=729) part_38_2187 part_767_2187 part_1496_2187

theorem part_281_2187 : Span 281 2187 := trits (r:=281) (m:=2187) grant826 grant827 grant825

theorem part_281_729 : Span 281 729 := trits (r:=281) (m:=729) part_281_2187 grant828 grant824

theorem part_38_243 : Span 38 243 := trits (r:=38) (m:=243) part_38_729 part_281_729 grant829

theorem part_119_2187 : Span 119 2187 := trits (r:=119) (m:=2187) grant848 grant846 grant847

theorem part_12512_19683 : Span 12512 19683 := trits (r:=12512) (m:=19683) grant843 grant844 grant842

theorem part_5951_6561 : Span 5951 6561 := trits (r:=5951) (m:=6561) grant5728 part_12512_19683 grant841

theorem part_1577_2187 : Span 1577 2187 := trits (r:=1577) (m:=2187) grant845 grant840 part_5951_6561

theorem part_119_729 : Span 119 729 := trits (r:=119) (m:=729) part_119_2187 grant849 part_1577_2187

theorem part_362_6561 : Span 362 6561 := trits (r:=362) (m:=6561) grant859 grant860 grant858

theorem part_362_2187 : Span 362 2187 := trits (r:=362) (m:=2187) part_362_6561 grant861 grant862

theorem part_1091_6561 : Span 1091 6561 := trits (r:=1091) (m:=6561) grant856 grant854 grant855

theorem part_5465_6561 : Span 5465 6561 := trits (r:=5465) (m:=6561) grant853 grant851 grant852

theorem part_1091_2187 : Span 1091 2187 := trits (r:=1091) (m:=2187) part_1091_6561 grant850 part_5465_6561

theorem part_362_729 : Span 362 729 := trits (r:=362) (m:=729) part_362_2187 part_1091_2187 grant857

theorem part_605_19683 : Span 605 19683 := trits (r:=605) (m:=19683) grant833 grant834 grant832

theorem part_13727_19683 : Span 13727 19683 := trits (r:=13727) (m:=19683) grant836 grant837 grant838

theorem part_605_6561 : Span 605 6561 := trits (r:=605) (m:=6561) part_605_19683 grant835 part_13727_19683

theorem part_605_2187 : Span 605 2187 := trits (r:=605) (m:=2187) part_605_6561 grant5592 grant5591

theorem part_2063_2187 : Span 2063 2187 := trits (r:=2063) (m:=2187) grant831 grant5632 grant830

theorem part_605_729 : Span 605 729 := trits (r:=605) (m:=729) part_605_2187 grant839 part_2063_2187

theorem part_119_243 : Span 119 243 := trits (r:=119) (m:=243) part_119_729 part_362_729 part_605_729

theorem part_38_81 : Span 38 81 := trits (r:=38) (m:=81) part_38_243 part_119_243 grant805

theorem part_1604_2187 : Span 1604 2187 := trits (r:=1604) (m:=2187) grant865 grant863 grant864

theorem part_146_729 : Span 146 729 := trits (r:=146) (m:=729) grant866 grant867 part_1604_2187

theorem part_1118_6561 : Span 1118 6561 := trits (r:=1118) (m:=6561) grant876 grant877 grant875

theorem part_3305_19683 : Span 3305 19683 := trits (r:=3305) (m:=19683) grant868 grant869 grant870

theorem part_16427_19683 : Span 16427 19683 := trits (r:=16427) (m:=19683) grant874 grant872 grant873

theorem part_3305_6561 : Span 3305 6561 := trits (r:=3305) (m:=6561) part_3305_19683 grant871 part_16427_19683

theorem part_1118_2187 : Span 1118 2187 := trits (r:=1118) (m:=2187) part_1118_6561 part_3305_6561 grant5583

theorem part_389_729 : Span 389 729 := trits (r:=389) (m:=729) grant879 part_1118_2187 grant878

theorem part_2819_6561 : Span 2819 6561 := trits (r:=2819) (m:=6561) grant881 grant882 grant880

theorem part_632_2187 : Span 632 2187 := trits (r:=632) (m:=2187) grant884 part_2819_6561 grant883

theorem part_632_729 : Span 632 729 := trits (r:=632) (m:=729) part_632_2187 grant885 grant886

theorem part_146_243 : Span 146 243 := trits (r:=146) (m:=243) part_146_729 part_389_729 part_632_729

theorem part_65_81 : Span 65 81 := trits (r:=65) (m:=81) grant888 part_146_243 grant887

theorem part_11_27 : Span 11 27 := trits (r:=11) (m:=27) part_11_81 part_38_81 part_65_81

end CollatzConjecture.Row314Shared54Coupons
