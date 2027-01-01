import Collatz.Community.Ledger.Row314Shared54Grants08B00
import Collatz.Community.Ledger.Row314Shared54Grants08B01
import Collatz.Community.Ledger.Row314Shared54Grants08B02
import Collatz.Community.Ledger.Row314Shared54Grants08B03
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_8_2187 : Span 8 2187 := trits (r:=8) (m:=2187) grant5702 grant181 grant182

theorem part_8_729 : Span 8 729 := trits (r:=8) (m:=729) part_8_2187 grant183 grant180

theorem part_980_6561 : Span 980 6561 := trits (r:=980) (m:=6561) grant175 grant173 grant174

theorem part_5354_6561 : Span 5354 6561 := trits (r:=5354) (m:=6561) grant172 grant170 grant171

theorem part_980_2187 : Span 980 2187 := trits (r:=980) (m:=2187) part_980_6561 grant169 part_5354_6561

theorem part_1709_2187 : Span 1709 2187 := trits (r:=1709) (m:=2187) grant176 grant177 grant178

theorem part_251_729 : Span 251 729 := trits (r:=251) (m:=729) grant168 part_980_2187 part_1709_2187

theorem part_8_243 : Span 8 243 := trits (r:=8) (m:=243) part_8_729 part_251_729 grant179

theorem part_413_729 : Span 413 729 := trits (r:=413) (m:=729) grant191 grant189 grant190

theorem part_656_729 : Span 656 729 := trits (r:=656) (m:=729) grant186 grant187 grant185

theorem part_170_243 : Span 170 243 := trits (r:=170) (m:=243) grant188 part_413_729 part_656_729

theorem part_8_81 : Span 8 81 := trits (r:=8) (m:=81) part_8_243 grant184 part_170_243

theorem part_13319_19683 : Span 13319 19683 := trits (r:=13319) (m:=19683) grant195 grant196 grant197

theorem part_197_6561 : Span 197 6561 := trits (r:=197) (m:=6561) grant193 grant194 part_13319_19683

theorem part_4571_6561 : Span 4571 6561 := trits (r:=4571) (m:=6561) grant5782 grant5399 grant5400

theorem part_197_2187 : Span 197 2187 := trits (r:=197) (m:=2187) part_197_6561 grant198 part_4571_6561

theorem part_197_729 : Span 197 729 := trits (r:=197) (m:=729) part_197_2187 grant199 grant192

theorem part_1169_2187 : Span 1169 2187 := trits (r:=1169) (m:=2187) grant201 grant202 grant200

theorem part_440_729 : Span 440 729 := trits (r:=440) (m:=729) grant204 part_1169_2187 grant203

theorem part_1412_2187 : Span 1412 2187 := trits (r:=1412) (m:=2187) grant207 grant206 grant5655

theorem part_683_729 : Span 683 729 := trits (r:=683) (m:=729) grant205 part_1412_2187 grant208

theorem part_197_243 : Span 197 243 := trits (r:=197) (m:=243) part_197_729 part_440_729 part_683_729

theorem part_35_81 : Span 35 81 := trits (r:=35) (m:=81) grant209 grant210 part_197_243

theorem part_62_729 : Span 62 729 := trits (r:=62) (m:=729) grant122 grant123 grant124

theorem part_1034_2187 : Span 1034 2187 := trits (r:=1034) (m:=2187) grant111 grant109 grant110

theorem part_1763_2187 : Span 1763 2187 := trits (r:=1763) (m:=2187) grant112 grant113 grant114

theorem part_305_729 : Span 305 729 := trits (r:=305) (m:=729) grant115 part_1034_2187 part_1763_2187

theorem part_2735_6561 : Span 2735 6561 := trits (r:=2735) (m:=6561) grant116 grant117 grant118

theorem part_548_2187 : Span 548 2187 := trits (r:=548) (m:=2187) grant5545 part_2735_6561 grant119

theorem part_548_729 : Span 548 729 := trits (r:=548) (m:=729) part_548_2187 grant120 grant121

theorem part_62_243 : Span 62 243 := trits (r:=62) (m:=243) part_62_729 part_305_729 part_548_729

theorem part_2330_6561 : Span 2330 6561 := trits (r:=2330) (m:=6561) grant134 grant135 grant136

theorem part_143_2187 : Span 143 2187 := trits (r:=143) (m:=2187) grant5551 part_2330_6561 grant133

theorem part_5246_6561 : Span 5246 6561 := trits (r:=5246) (m:=6561) grant5283 grant5284 grant5769

theorem part_872_2187 : Span 872 2187 := trits (r:=872) (m:=2187) grant5580 grant5686 part_5246_6561

theorem part_1601_19683 : Span 1601 19683 := trits (r:=1601) (m:=19683) grant129 grant130 grant128

theorem part_14723_19683 : Span 14723 19683 := trits (r:=14723) (m:=19683) grant126 grant127 grant125

theorem part_1601_6561 : Span 1601 6561 := trits (r:=1601) (m:=6561) part_1601_19683 grant5777 part_14723_19683

theorem part_3788_6561 : Span 3788 6561 := trits (r:=3788) (m:=6561) grant131 grant5734 grant132

theorem part_1601_2187 : Span 1601 2187 := trits (r:=1601) (m:=2187) part_1601_6561 part_3788_6561 grant5581

theorem part_143_729 : Span 143 729 := trits (r:=143) (m:=729) part_143_2187 part_872_2187 part_1601_2187

theorem part_143_243 : Span 143 243 := trits (r:=143) (m:=243) part_143_729 grant137 grant138

theorem part_224_2187 : Span 224 2187 := trits (r:=224) (m:=2187) grant5631 grant154 grant153

theorem part_953_2187 : Span 953 2187 := trits (r:=953) (m:=2187) grant157 grant155 grant156

theorem part_14804_19683 : Span 14804 19683 := trits (r:=14804) (m:=19683) grant158 grant159 grant160

theorem part_1682_6561 : Span 1682 6561 := trits (r:=1682) (m:=6561) grant161 grant5807 part_14804_19683

theorem part_3869_6561 : Span 3869 6561 := trits (r:=3869) (m:=6561) grant5843 grant162 grant163

theorem part_6056_6561 : Span 6056 6561 := trits (r:=6056) (m:=6561) grant165 grant166 grant164

theorem part_1682_2187 : Span 1682 2187 := trits (r:=1682) (m:=2187) part_1682_6561 part_3869_6561 part_6056_6561

theorem part_224_729 : Span 224 729 := trits (r:=224) (m:=729) part_224_2187 part_953_2187 part_1682_2187

theorem part_2897_6561 : Span 2897 6561 := trits (r:=2897) (m:=6561) grant143 grant141 grant142

theorem part_710_2187 : Span 710 2187 := trits (r:=710) (m:=2187) grant140 part_2897_6561 grant139

theorem part_1439_6561 : Span 1439 6561 := trits (r:=1439) (m:=6561) grant151 grant5869 grant150

theorem part_18935_19683 : Span 18935 19683 := trits (r:=18935) (m:=19683) grant146 grant147 grant148

theorem part_5813_6561 : Span 5813 6561 := trits (r:=5813) (m:=6561) grant149 grant145 part_18935_19683

theorem part_1439_2187 : Span 1439 2187 := trits (r:=1439) (m:=2187) part_1439_6561 grant144 part_5813_6561

theorem part_710_729 : Span 710 729 := trits (r:=710) (m:=729) part_710_2187 part_1439_2187 grant152

theorem part_224_243 : Span 224 243 := trits (r:=224) (m:=243) part_224_729 grant167 part_710_729

theorem part_62_81 : Span 62 81 := trits (r:=62) (m:=81) part_62_243 part_143_243 part_224_243

theorem part_8_27 : Span 8 27 := trits (r:=8) (m:=27) part_8_81 part_35_81 part_62_81

end CollatzConjecture.Row314Shared54Coupons
