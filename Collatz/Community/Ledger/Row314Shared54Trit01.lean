import Collatz.Community.Ledger.Row314Shared54Grants01B00
import Collatz.Community.Ledger.Row314Shared54Grants01B01
import Collatz.Community.Ledger.Row314Shared54Grants01B02
import Collatz.Community.Ledger.Row314Shared54Grants01B03
import Collatz.Community.Ledger.Row314Shared54Grants01B04
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_2188_6561 : Span 2188 6561 := trits (r:=2188) (m:=6561) grant5167 grant5168 grant5166

theorem part_17497_19683 : Span 17497 19683 := trits (r:=17497) (m:=19683) grant5171 grant5172 grant5170

theorem part_4375_6561 : Span 4375 6561 := trits (r:=4375) (m:=6561) grant5173 grant5169 part_17497_19683

theorem part_1_2187 : Span 1 2187 := trits (r:=1) (m:=2187) grant5165 part_2188_6561 part_4375_6561

theorem part_1_729 : Span 1 729 := trits (r:=1) (m:=729) part_1_2187 grant5497 grant5174

theorem part_244_2187 : Span 244 2187 := trits (r:=244) (m:=2187) grant5185 grant5186 grant5184

theorem part_5347_6561 : Span 5347 6561 := trits (r:=5347) (m:=6561) grant5188 grant5189 grant5190

theorem part_973_2187 : Span 973 2187 := trits (r:=973) (m:=2187) grant5191 grant5187 part_5347_6561

theorem part_1702_19683 : Span 1702 19683 := trits (r:=1702) (m:=19683) grant5179 grant5180 grant5181

theorem part_1702_6561 : Span 1702 6561 := trits (r:=1702) (m:=6561) part_1702_19683 grant5177 grant5178

theorem part_3889_6561 : Span 3889 6561 := trits (r:=3889) (m:=6561) grant5182 grant5183 grant5785

theorem part_6076_6561 : Span 6076 6561 := trits (r:=6076) (m:=6561) grant5176 grant5175 grant5897

theorem part_1702_2187 : Span 1702 2187 := trits (r:=1702) (m:=2187) part_1702_6561 part_3889_6561 part_6076_6561

theorem part_244_729 : Span 244 729 := trits (r:=244) (m:=729) part_244_2187 part_973_2187 part_1702_2187

theorem part_487_19683 : Span 487 19683 := trits (r:=487) (m:=19683) grant5208 grant5209 grant5207

theorem part_487_6561 : Span 487 6561 := trits (r:=487) (m:=6561) part_487_19683 grant5210 grant5206

theorem part_9235_19683 : Span 9235 19683 := trits (r:=9235) (m:=19683) grant5203 grant5204 grant5202

theorem part_2674_6561 : Span 2674 6561 := trits (r:=2674) (m:=6561) grant5201 part_9235_19683 grant5839

theorem part_487_2187 : Span 487 2187 := trits (r:=487) (m:=2187) part_487_6561 part_2674_6561 grant5205

theorem part_3403_6561 : Span 3403 6561 := trits (r:=3403) (m:=6561) grant5198 grant5199 grant5197

theorem part_18712_19683 : Span 18712 19683 := trits (r:=18712) (m:=19683) grant5193 grant5194 grant5195

theorem part_5590_6561 : Span 5590 6561 := trits (r:=5590) (m:=6561) grant5192 grant5899 part_18712_19683

theorem part_1216_2187 : Span 1216 2187 := trits (r:=1216) (m:=2187) grant5196 part_3403_6561 part_5590_6561

theorem part_487_729 : Span 487 729 := trits (r:=487) (m:=729) part_487_2187 part_1216_2187 grant5200

theorem part_1_243 : Span 1 243 := trits (r:=1) (m:=243) part_1_729 part_244_729 part_487_729

theorem part_163_729 : Span 163 729 := trits (r:=163) (m:=729) grant5133 grant5134 grant5135

theorem part_406_6561 : Span 406 6561 := trits (r:=406) (m:=6561) grant5139 grant5138 grant5760

theorem part_4780_6561 : Span 4780 6561 := trits (r:=4780) (m:=6561) grant5141 grant5142 grant5828

theorem part_406_2187 : Span 406 2187 := trits (r:=406) (m:=2187) part_406_6561 grant5140 part_4780_6561

theorem part_5509_6561 : Span 5509 6561 := trits (r:=5509) (m:=6561) grant5143 grant5144 grant5145

theorem part_1135_2187 : Span 1135 2187 := trits (r:=1135) (m:=2187) grant5146 grant5147 part_5509_6561

theorem part_1864_2187 : Span 1864 2187 := trits (r:=1864) (m:=2187) grant5136 grant5663 grant5137

theorem part_406_729 : Span 406 729 := trits (r:=406) (m:=729) part_406_2187 part_1135_2187 part_1864_2187

theorem part_15958_19683 : Span 15958 19683 := trits (r:=15958) (m:=19683) grant5161 grant5162 grant5163

theorem part_2836_6561 : Span 2836 6561 := trits (r:=2836) (m:=6561) grant5164 grant5160 part_15958_19683

theorem part_649_2187 : Span 649 2187 := trits (r:=649) (m:=2187) grant5159 part_2836_6561 grant5158

theorem part_16687_19683 : Span 16687 19683 := trits (r:=16687) (m:=19683) grant5149 grant5150 grant5151

theorem part_3565_6561 : Span 3565 6561 := trits (r:=3565) (m:=6561) grant5152 grant5153 part_16687_19683

theorem part_5752_6561 : Span 5752 6561 := trits (r:=5752) (m:=6561) grant5156 grant5154 grant5155

theorem part_1378_2187 : Span 1378 2187 := trits (r:=1378) (m:=2187) grant5148 part_3565_6561 part_5752_6561

theorem part_649_729 : Span 649 729 := trits (r:=649) (m:=729) part_649_2187 part_1378_2187 grant5157

theorem part_163_243 : Span 163 243 := trits (r:=163) (m:=243) part_163_729 part_406_729 part_649_729

theorem part_1_81 : Span 1 81 := trits (r:=1) (m:=81) part_1_243 grant5211 part_163_243

theorem part_28_729 : Span 28 729 := trits (r:=28) (m:=729) grant5255 grant5512 grant5254

theorem part_271_6561 : Span 271 6561 := trits (r:=271) (m:=6561) grant5262 grant5263 grant5261

theorem part_2458_6561 : Span 2458 6561 := trits (r:=2458) (m:=6561) grant5266 grant5264 grant5265

theorem part_17767_19683 : Span 17767 19683 := trits (r:=17767) (m:=19683) grant5258 grant5256 grant5257

theorem part_4645_6561 : Span 4645 6561 := trits (r:=4645) (m:=6561) grant5259 grant5260 part_17767_19683

theorem part_271_2187 : Span 271 2187 := trits (r:=271) (m:=2187) part_271_6561 part_2458_6561 part_4645_6561

theorem part_1000_2187 : Span 1000 2187 := trits (r:=1000) (m:=2187) grant5269 grant5267 grant5268

theorem part_271_729 : Span 271 729 := trits (r:=271) (m:=729) part_271_2187 part_1000_2187 grant5270

theorem part_4159_6561 : Span 4159 6561 := trits (r:=4159) (m:=6561) grant5247 grant5245 grant5246

theorem part_19468_19683 : Span 19468 19683 := trits (r:=19468) (m:=19683) grant5250 grant5251 grant5252

theorem part_6346_6561 : Span 6346 6561 := trits (r:=6346) (m:=6561) grant5248 grant5249 part_19468_19683

theorem part_1972_2187 : Span 1972 2187 := trits (r:=1972) (m:=2187) grant5606 part_4159_6561 part_6346_6561

theorem part_514_729 : Span 514 729 := trits (r:=514) (m:=729) grant5253 grant5244 part_1972_2187

theorem part_28_243 : Span 28 243 := trits (r:=28) (m:=243) part_28_729 part_271_729 part_514_729

theorem part_433_6561 : Span 433 6561 := trits (r:=433) (m:=6561) grant5233 grant5789 grant5232

theorem part_4807_6561 : Span 4807 6561 := trits (r:=4807) (m:=6561) grant5234 grant5235 grant5236

theorem part_433_2187 : Span 433 2187 := trits (r:=433) (m:=2187) part_433_6561 grant5704 part_4807_6561

theorem part_7723_19683 : Span 7723 19683 := trits (r:=7723) (m:=19683) grant5239 grant5240 grant5238

theorem part_1162_6561 : Span 1162 6561 := trits (r:=1162) (m:=6561) grant5242 part_7723_19683 grant5241

theorem part_1162_2187 : Span 1162 2187 := trits (r:=1162) (m:=2187) part_1162_6561 grant5697 grant5237

theorem part_433_729 : Span 433 729 := trits (r:=433) (m:=729) part_433_2187 part_1162_2187 grant5243

theorem part_12340_19683 : Span 12340 19683 := trits (r:=12340) (m:=19683) grant5216 grant5217 grant5218

theorem part_5779_6561 : Span 5779 6561 := trits (r:=5779) (m:=6561) grant5215 part_12340_19683 grant5214

theorem part_1405_2187 : Span 1405 2187 := trits (r:=1405) (m:=2187) grant5213 grant5994 part_5779_6561

theorem part_17443_19683 : Span 17443 19683 := trits (r:=17443) (m:=19683) grant5225 grant5226 grant5227

theorem part_4321_6561 : Span 4321 6561 := trits (r:=4321) (m:=6561) grant5228 grant5229 part_17443_19683

theorem part_19630_19683 : Span 19630 19683 := trits (r:=19630) (m:=19683) grant5222 grant5223 grant5221

theorem part_6508_6561 : Span 6508 6561 := trits (r:=6508) (m:=6561) grant5219 grant5220 part_19630_19683

theorem part_2134_2187 : Span 2134 2187 := trits (r:=2134) (m:=2187) grant5224 part_4321_6561 part_6508_6561

theorem part_676_729 : Span 676 729 := trits (r:=676) (m:=729) grant5230 part_1405_2187 part_2134_2187

theorem part_190_243 : Span 190 243 := trits (r:=190) (m:=243) grant5231 part_433_729 part_676_729

theorem part_28_81 : Span 28 81 := trits (r:=28) (m:=81) part_28_243 grant5212 part_190_243

theorem part_541_2187 : Span 541 2187 := trits (r:=541) (m:=2187) grant5124 grant5572 grant5564

theorem part_541_729 : Span 541 729 := trits (r:=541) (m:=729) part_541_2187 grant5125 grant5123

theorem part_55_243 : Span 55 243 := trits (r:=55) (m:=243) grant5122 grant5453 part_541_729

theorem part_865_2187 : Span 865 2187 := trits (r:=865) (m:=2187) grant5665 grant5127 grant5128

theorem part_136_729 : Span 136 729 := trits (r:=136) (m:=729) grant5126 part_865_2187 grant5129

theorem part_1837_2187 : Span 1837 2187 := trits (r:=1837) (m:=2187) grant5621 grant5130 grant5131

theorem part_379_729 : Span 379 729 := trits (r:=379) (m:=729) grant5487 grant5132 part_1837_2187

theorem part_622_729 : Span 622 729 := trits (r:=622) (m:=729) grant5530 grant5474 grant5499

theorem part_136_243 : Span 136 243 := trits (r:=136) (m:=243) part_136_729 part_379_729 part_622_729

theorem part_13339_19683 : Span 13339 19683 := trits (r:=13339) (m:=19683) grant5104 grant5105 grant5106

theorem part_217_6561 : Span 217 6561 := trits (r:=217) (m:=6561) grant5102 grant5103 part_13339_19683

theorem part_2404_6561 : Span 2404 6561 := trits (r:=2404) (m:=6561) grant5108 grant5109 grant5107

theorem part_4591_6561 : Span 4591 6561 := trits (r:=4591) (m:=6561) grant5099 grant5100 grant5101

theorem part_217_2187 : Span 217 2187 := trits (r:=217) (m:=2187) part_217_6561 part_2404_6561 part_4591_6561

theorem part_217_729 : Span 217 729 := trits (r:=217) (m:=729) part_217_2187 grant5097 grant5098

theorem part_4834_6561 : Span 4834 6561 := trits (r:=4834) (m:=6561) grant5114 grant5112 grant5113

theorem part_460_2187 : Span 460 2187 := trits (r:=460) (m:=2187) grant5110 grant5111 part_4834_6561

theorem part_460_729 : Span 460 729 := trits (r:=460) (m:=729) part_460_2187 grant5115 grant5471

theorem part_1432_2187 : Span 1432 2187 := trits (r:=1432) (m:=2187) grant5121 grant5119 grant5120

theorem part_2161_2187 : Span 2161 2187 := trits (r:=2161) (m:=2187) grant5590 grant5117 grant5116

theorem part_703_729 : Span 703 729 := trits (r:=703) (m:=729) grant5118 part_1432_2187 part_2161_2187

theorem part_217_243 : Span 217 243 := trits (r:=217) (m:=243) part_217_729 part_460_729 part_703_729

theorem part_55_81 : Span 55 81 := trits (r:=55) (m:=81) part_55_243 part_136_243 part_217_243

theorem part_1_27 : Span 1 27 := trits (r:=1) (m:=27) part_1_81 part_28_81 part_55_81

end CollatzConjecture.Row314Shared54Coupons
