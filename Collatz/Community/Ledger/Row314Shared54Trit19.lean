import Collatz.Community.Ledger.Row314Shared54Grants19B00
import Collatz.Community.Ledger.Row314Shared54Grants19B01
import Collatz.Community.Ledger.Row314Shared54Grants19B02
import Collatz.Community.Ledger.Row314Shared54Grants19B03
import Collatz.Community.Ledger.Row314Shared54Grants19B04
import Collatz.Community.Ledger.Row314Shared54Grants19B05
import Collatz.Community.Ledger.Row314Shared54Grants19B06
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_19_2187 : Span 19 2187 := trits (r:=19) (m:=2187) grant5041 grant5042 grant5043

theorem part_2935_19683 : Span 2935 19683 := trits (r:=2935) (m:=19683) grant5034 grant5032 grant5033

theorem part_9496_19683 : Span 9496 19683 := trits (r:=9496) (m:=19683) grant5035 grant5036 grant5037

theorem part_153838_177147 : Span 153838 177147 := trits (r:=153838) (m:=177147) grant5992 grant5993 grant5029

theorem part_35740_59049 : Span 35740 59049 := trits (r:=35740) (m:=59049) grant5990 grant5991 part_153838_177147

theorem part_16057_19683 : Span 16057 19683 := trits (r:=16057) (m:=19683) grant5031 part_35740_59049 grant5030

theorem part_2935_6561 : Span 2935 6561 := trits (r:=2935) (m:=6561) part_2935_19683 part_9496_19683 part_16057_19683

theorem part_748_2187 : Span 748 2187 := trits (r:=748) (m:=2187) grant5039 part_2935_6561 grant5038

theorem part_19_729 : Span 19 729 := trits (r:=19) (m:=729) part_19_2187 part_748_2187 grant5040

theorem part_6823_19683 : Span 6823 19683 := trits (r:=6823) (m:=19683) grant5012 grant5010 grant5011

theorem part_262_6561 : Span 262 6561 := trits (r:=262) (m:=6561) grant5009 part_6823_19683 grant5013

theorem part_262_2187 : Span 262 2187 := trits (r:=262) (m:=2187) part_262_6561 grant5007 grant5008

theorem part_991_6561 : Span 991 6561 := trits (r:=991) (m:=6561) grant5016 grant5014 grant5015

theorem part_5365_6561 : Span 5365 6561 := trits (r:=5365) (m:=6561) grant5019 grant5020 grant5018

theorem part_991_2187 : Span 991 2187 := trits (r:=991) (m:=2187) part_991_6561 grant5017 part_5365_6561

theorem part_6094_6561 : Span 6094 6561 := trits (r:=6094) (m:=6561) grant5003 grant5004 grant5005

theorem part_1720_2187 : Span 1720 2187 := trits (r:=1720) (m:=2187) grant5006 grant5002 part_6094_6561

theorem part_262_729 : Span 262 729 := trits (r:=262) (m:=729) part_262_2187 part_991_2187 part_1720_2187

theorem part_505_2187 : Span 505 2187 := trits (r:=505) (m:=2187) grant5026 grant5027 grant5028

theorem part_1234_2187 : Span 1234 2187 := trits (r:=1234) (m:=2187) grant5023 grant5021 grant5022

theorem part_1963_2187 : Span 1963 2187 := trits (r:=1963) (m:=2187) grant5024 grant5025 grant5662

theorem part_505_729 : Span 505 729 := trits (r:=505) (m:=729) part_505_2187 part_1234_2187 part_1963_2187

theorem part_19_243 : Span 19 243 := trits (r:=19) (m:=243) part_19_729 part_262_729 part_505_729

theorem part_100_729 : Span 100 729 := trits (r:=100) (m:=729) grant5492 grant5045 grant5044

theorem part_3988_6561 : Span 3988 6561 := trits (r:=3988) (m:=6561) grant5049 grant5050 grant5048

theorem part_1801_2187 : Span 1801 2187 := trits (r:=1801) (m:=2187) grant5047 part_3988_6561 grant5046

theorem part_343_729 : Span 343 729 := trits (r:=343) (m:=729) grant5051 grant5520 part_1801_2187

theorem part_586_6561 : Span 586 6561 := trits (r:=586) (m:=6561) grant5052 grant5053 grant5054

theorem part_2773_6561 : Span 2773 6561 := trits (r:=2773) (m:=6561) grant5056 grant5057 grant5055

theorem part_586_2187 : Span 586 2187 := trits (r:=586) (m:=2187) part_586_6561 part_2773_6561 grant5058

theorem part_1315_2187 : Span 1315 2187 := trits (r:=1315) (m:=2187) grant5060 grant5714 grant5059

theorem part_586_729 : Span 586 729 := trits (r:=586) (m:=729) part_586_2187 part_1315_2187 grant5061

theorem part_100_243 : Span 100 243 := trits (r:=100) (m:=243) part_100_729 part_343_729 part_586_729

theorem part_910_19683 : Span 910 19683 := trits (r:=910) (m:=19683) grant4987 grant4988 grant4986

theorem part_910_6561 : Span 910 6561 := trits (r:=910) (m:=6561) part_910_19683 grant4984 grant4985

theorem part_3097_6561 : Span 3097 6561 := trits (r:=3097) (m:=6561) grant4989 grant4990 grant4991

theorem part_5284_6561 : Span 5284 6561 := trits (r:=5284) (m:=6561) grant4983 grant4981 grant4982

theorem part_910_2187 : Span 910 2187 := trits (r:=910) (m:=2187) part_910_6561 part_3097_6561 part_5284_6561

theorem part_14761_19683 : Span 14761 19683 := trits (r:=14761) (m:=19683) grant4998 grant4999 grant5000

theorem part_1639_6561 : Span 1639 6561 := trits (r:=1639) (m:=6561) grant4996 grant4997 part_14761_19683

theorem part_3826_6561 : Span 3826 6561 := trits (r:=3826) (m:=6561) grant4994 grant4992 grant4993

theorem part_1639_2187 : Span 1639 2187 := trits (r:=1639) (m:=2187) part_1639_6561 part_3826_6561 grant4995

theorem part_181_729 : Span 181 729 := trits (r:=181) (m:=729) grant5001 part_910_2187 part_1639_2187

theorem part_2611_19683 : Span 2611 19683 := trits (r:=2611) (m:=19683) grant4967 grant4968 grant4969

theorem part_9172_19683 : Span 9172 19683 := trits (r:=9172) (m:=19683) grant4971 grant4972 grant4970

theorem part_2611_6561 : Span 2611 6561 := trits (r:=2611) (m:=6561) part_2611_19683 part_9172_19683 grant4966

theorem part_424_2187 : Span 424 2187 := trits (r:=424) (m:=2187) grant5601 part_2611_6561 grant4965

theorem part_3340_6561 : Span 3340 6561 := trits (r:=3340) (m:=6561) grant4973 grant4974 grant4975

theorem part_5527_6561 : Span 5527 6561 := trits (r:=5527) (m:=6561) grant4977 grant4978 grant4976

theorem part_1153_2187 : Span 1153 2187 := trits (r:=1153) (m:=2187) grant4979 part_3340_6561 part_5527_6561

theorem part_1882_2187 : Span 1882 2187 := trits (r:=1882) (m:=2187) grant4963 grant4964 grant4962

theorem part_424_729 : Span 424 729 := trits (r:=424) (m:=729) part_424_2187 part_1153_2187 part_1882_2187

theorem part_181_243 : Span 181 243 := trits (r:=181) (m:=243) part_181_729 part_424_729 grant4980

theorem part_19_81 : Span 19 81 := trits (r:=19) (m:=81) part_19_243 part_100_243 part_181_243

theorem part_127_6561 : Span 127 6561 := trits (r:=127) (m:=6561) grant5072 grant5073 grant5074

theorem part_15436_19683 : Span 15436 19683 := trits (r:=15436) (m:=19683) grant5077 grant5075 grant5076

theorem part_2314_6561 : Span 2314 6561 := trits (r:=2314) (m:=6561) grant5078 grant5079 part_15436_19683

theorem part_4501_19683 : Span 4501 19683 := trits (r:=4501) (m:=19683) grant5084 grant5085 grant5086

theorem part_11062_19683 : Span 11062 19683 := trits (r:=11062) (m:=19683) grant5082 grant5080 grant5081

theorem part_4501_6561 : Span 4501 6561 := trits (r:=4501) (m:=6561) part_4501_19683 part_11062_19683 grant5083

theorem part_127_2187 : Span 127 2187 := trits (r:=127) (m:=2187) part_127_6561 part_2314_6561 part_4501_6561

theorem part_856_2187 : Span 856 2187 := trits (r:=856) (m:=2187) grant5088 grant5089 grant5087

theorem part_127_729 : Span 127 729 := trits (r:=127) (m:=729) part_127_2187 part_856_2187 grant5090

theorem part_5473_6561 : Span 5473 6561 := trits (r:=5473) (m:=6561) grant5064 grant5065 grant5066

theorem part_1099_2187 : Span 1099 2187 := trits (r:=1099) (m:=2187) grant5062 grant5063 part_5473_6561

theorem part_370_729 : Span 370 729 := trits (r:=370) (m:=729) grant5068 part_1099_2187 grant5067

theorem part_613_729 : Span 613 729 := trits (r:=613) (m:=729) grant5069 grant5070 grant5071

theorem part_127_243 : Span 127 243 := trits (r:=127) (m:=243) part_127_729 part_370_729 part_613_729

theorem part_208_2187 : Span 208 2187 := trits (r:=208) (m:=2187) grant5093 grant5569 grant5092

theorem part_208_729 : Span 208 729 := trits (r:=208) (m:=729) part_208_2187 grant5091 grant5494

theorem part_208_243 : Span 208 243 := trits (r:=208) (m:=243) part_208_729 grant5094 grant5095

theorem part_46_81 : Span 46 81 := trits (r:=46) (m:=81) grant5096 part_127_243 part_208_243

theorem part_2341_19683 : Span 2341 19683 := trits (r:=2341) (m:=19683) grant4888 grant4889 grant4890

theorem part_2341_6561 : Span 2341 6561 := trits (r:=2341) (m:=6561) part_2341_19683 grant4891 grant4892

theorem part_4528_6561 : Span 4528 6561 := trits (r:=4528) (m:=6561) grant4893 grant5837 grant5838

theorem part_154_2187 : Span 154 2187 := trits (r:=154) (m:=2187) grant4887 part_2341_6561 part_4528_6561

theorem part_7444_19683 : Span 7444 19683 := trits (r:=7444) (m:=19683) grant4906 grant4904 grant4905

theorem part_883_6561 : Span 883 6561 := trits (r:=883) (m:=6561) grant4903 part_7444_19683 grant4907

theorem part_9631_19683 : Span 9631 19683 := trits (r:=9631) (m:=19683) grant4909 grant4910 grant4911

theorem part_3070_6561 : Span 3070 6561 := trits (r:=3070) (m:=6561) grant4908 part_9631_19683 grant5803

theorem part_5257_19683 : Span 5257 19683 := trits (r:=5257) (m:=19683) grant4895 grant4896 grant4894

theorem part_11818_19683 : Span 11818 19683 := trits (r:=11818) (m:=19683) grant4899 grant4897 grant4898

theorem part_18379_19683 : Span 18379 19683 := trits (r:=18379) (m:=19683) grant4900 grant4901 grant4902

theorem part_5257_6561 : Span 5257 6561 := trits (r:=5257) (m:=6561) part_5257_19683 part_11818_19683 part_18379_19683

theorem part_883_2187 : Span 883 2187 := trits (r:=883) (m:=2187) part_883_6561 part_3070_6561 part_5257_6561

theorem part_1612_6561 : Span 1612 6561 := trits (r:=1612) (m:=6561) grant4918 grant4919 grant4917

theorem part_5986_19683 : Span 5986 19683 := trits (r:=5986) (m:=19683) grant4913 grant4914 grant4915

theorem part_5986_6561 : Span 5986 6561 := trits (r:=5986) (m:=6561) part_5986_19683 grant4916 grant4912

theorem part_1612_2187 : Span 1612 2187 := trits (r:=1612) (m:=2187) part_1612_6561 grant5577 part_5986_6561

theorem part_154_729 : Span 154 729 := trits (r:=154) (m:=729) part_154_2187 part_883_2187 part_1612_2187

theorem part_397_2187 : Span 397 2187 := trits (r:=397) (m:=2187) grant4926 grant5562 grant4925

theorem part_5500_6561 : Span 5500 6561 := trits (r:=5500) (m:=6561) grant5773 grant4928 grant4929

theorem part_1126_2187 : Span 1126 2187 := trits (r:=1126) (m:=2187) grant4930 grant4927 part_5500_6561

theorem part_1855_6561 : Span 1855 6561 := trits (r:=1855) (m:=6561) grant4922 grant4923 grant4921

theorem part_1855_2187 : Span 1855 2187 := trits (r:=1855) (m:=2187) part_1855_6561 grant4924 grant4920

theorem part_397_729 : Span 397 729 := trits (r:=397) (m:=729) part_397_2187 part_1126_2187 part_1855_2187

theorem part_13762_19683 : Span 13762 19683 := trits (r:=13762) (m:=19683) grant4959 grant4960 grant4961

theorem part_640_6561 : Span 640 6561 := trits (r:=640) (m:=6561) grant4957 grant4958 part_13762_19683

theorem part_2827_6561 : Span 2827 6561 := trits (r:=2827) (m:=6561) grant4951 grant4949 grant4950

theorem part_18136_19683 : Span 18136 19683 := trits (r:=18136) (m:=19683) grant4954 grant4955 grant4956

theorem part_5014_6561 : Span 5014 6561 := trits (r:=5014) (m:=6561) grant4952 grant4953 part_18136_19683

theorem part_640_2187 : Span 640 2187 := trits (r:=640) (m:=2187) part_640_6561 part_2827_6561 part_5014_6561

theorem part_1369_6561 : Span 1369 6561 := trits (r:=1369) (m:=6561) grant4942 grant4940 grant4941

theorem part_5743_19683 : Span 5743 19683 := trits (r:=5743) (m:=19683) grant4937 grant4938 grant4939

theorem part_12304_19683 : Span 12304 19683 := trits (r:=12304) (m:=19683) grant4933 grant4931 grant4932

theorem part_18865_19683 : Span 18865 19683 := trits (r:=18865) (m:=19683) grant4934 grant4935 grant4936

theorem part_5743_6561 : Span 5743 6561 := trits (r:=5743) (m:=6561) part_5743_19683 part_12304_19683 part_18865_19683

theorem part_1369_2187 : Span 1369 2187 := trits (r:=1369) (m:=2187) part_1369_6561 grant4943 part_5743_6561

theorem part_2098_6561 : Span 2098 6561 := trits (r:=2098) (m:=6561) grant4946 grant4947 grant4948

theorem part_4285_6561 : Span 4285 6561 := trits (r:=4285) (m:=6561) grant4944 grant5842 grant5729

theorem part_2098_2187 : Span 2098 2187 := trits (r:=2098) (m:=2187) part_2098_6561 part_4285_6561 grant4945

theorem part_640_729 : Span 640 729 := trits (r:=640) (m:=729) part_640_2187 part_1369_2187 part_2098_2187

theorem part_154_243 : Span 154 243 := trits (r:=154) (m:=243) part_154_729 part_397_729 part_640_729

theorem part_964_2187 : Span 964 2187 := trits (r:=964) (m:=2187) grant4883 grant4884 grant4885

theorem part_235_729 : Span 235 729 := trits (r:=235) (m:=729) grant4882 part_964_2187 grant4881

theorem part_478_729 : Span 478 729 := trits (r:=478) (m:=729) grant4875 grant5472 grant4876

theorem part_1450_2187 : Span 1450 2187 := trits (r:=1450) (m:=2187) grant5602 grant4879 grant4880

theorem part_721_729 : Span 721 729 := trits (r:=721) (m:=729) grant4878 part_1450_2187 grant4877

theorem part_235_243 : Span 235 243 := trits (r:=235) (m:=243) part_235_729 part_478_729 part_721_729

theorem part_73_81 : Span 73 81 := trits (r:=73) (m:=81) grant4886 part_154_243 part_235_243

theorem part_19_27 : Span 19 27 := trits (r:=19) (m:=27) part_19_81 part_46_81 part_73_81

end CollatzConjecture.Row314Shared54Coupons
