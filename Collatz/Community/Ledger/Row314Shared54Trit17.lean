import Collatz.Community.Ledger.Row314Shared54Grants17B00
import Collatz.Community.Ledger.Row314Shared54Grants17B01
import Collatz.Community.Ledger.Row314Shared54Grants17B02
import Collatz.Community.Ledger.Row314Shared54Grants17B03
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_44_2187 : Span 44 2187 := trits (r:=44) (m:=2187) grant215 grant5681 grant214

theorem part_1502_2187 : Span 1502 2187 := trits (r:=1502) (m:=2187) grant212 grant213 grant211

theorem part_44_729 : Span 44 729 := trits (r:=44) (m:=729) part_44_2187 grant5491 part_1502_2187

theorem part_15596_19683 : Span 15596 19683 := trits (r:=15596) (m:=19683) grant231 grant229 grant230

theorem part_2474_6561 : Span 2474 6561 := trits (r:=2474) (m:=6561) grant232 grant228 part_15596_19683

theorem part_287_2187 : Span 287 2187 := trits (r:=287) (m:=2187) grant5587 part_2474_6561 grant5598

theorem part_1016_6561 : Span 1016 6561 := trits (r:=1016) (m:=6561) grant218 grant217 grant5757

theorem part_1016_2187 : Span 1016 2187 := trits (r:=1016) (m:=2187) part_1016_6561 grant219 grant216

theorem part_6119_19683 : Span 6119 19683 := trits (r:=6119) (m:=19683) grant220 grant221 grant222

theorem part_12680_19683 : Span 12680 19683 := trits (r:=12680) (m:=19683) grant224 grant225 grant223

theorem part_6119_6561 : Span 6119 6561 := trits (r:=6119) (m:=6561) part_6119_19683 part_12680_19683 grant226

theorem part_1745_2187 : Span 1745 2187 := trits (r:=1745) (m:=2187) grant227 grant5648 part_6119_6561

theorem part_287_729 : Span 287 729 := trits (r:=287) (m:=729) part_287_2187 part_1016_2187 part_1745_2187

theorem part_2717_6561 : Span 2717 6561 := trits (r:=2717) (m:=6561) grant236 grant237 grant235

theorem part_530_2187 : Span 530 2187 := trits (r:=530) (m:=2187) grant234 part_2717_6561 grant233

theorem part_12194_19683 : Span 12194 19683 := trits (r:=12194) (m:=19683) grant241 grant242 grant240

theorem part_5633_6561 : Span 5633 6561 := trits (r:=5633) (m:=6561) grant5827 part_12194_19683 grant239

theorem part_1259_2187 : Span 1259 2187 := trits (r:=1259) (m:=2187) grant243 grant238 part_5633_6561

theorem part_1988_2187 : Span 1988 2187 := trits (r:=1988) (m:=2187) grant244 grant245 grant246

theorem part_530_729 : Span 530 729 := trits (r:=530) (m:=729) part_530_2187 part_1259_2187 part_1988_2187

theorem part_44_243 : Span 44 243 := trits (r:=44) (m:=243) part_44_729 part_287_729 part_530_729

theorem part_368_19683 : Span 368 19683 := trits (r:=368) (m:=19683) grant255 grant256 grant257

theorem part_368_6561 : Span 368 6561 := trits (r:=368) (m:=6561) part_368_19683 grant258 grant259

theorem part_17864_19683 : Span 17864 19683 := trits (r:=17864) (m:=19683) grant254 grant252 grant253

theorem part_4742_6561 : Span 4742 6561 := trits (r:=4742) (m:=6561) grant250 grant251 part_17864_19683

theorem part_368_2187 : Span 368 2187 := trits (r:=368) (m:=2187) part_368_6561 grant249 part_4742_6561

theorem part_1826_2187 : Span 1826 2187 := trits (r:=1826) (m:=2187) grant262 grant263 grant261

theorem part_368_729 : Span 368 729 := trits (r:=368) (m:=729) part_368_2187 grant260 part_1826_2187

theorem part_125_243 : Span 125 243 := trits (r:=125) (m:=243) grant248 part_368_729 grant247

theorem part_44_81 : Span 44 81 := trits (r:=44) (m:=81) part_44_243 part_125_243 grant264

theorem part_2258_6561 : Span 2258 6561 := trits (r:=2258) (m:=6561) grant301 grant302 grant300

theorem part_71_2187 : Span 71 2187 := trits (r:=71) (m:=2187) grant5629 part_2258_6561 grant5695

theorem part_800_2187 : Span 800 2187 := trits (r:=800) (m:=2187) grant5630 grant5698 grant5713

theorem part_71_729 : Span 71 729 := trits (r:=71) (m:=729) part_71_2187 part_800_2187 grant303

theorem part_314_729 : Span 314 729 := trits (r:=314) (m:=729) grant305 grant306 grant304

theorem part_4202_19683 : Span 4202 19683 := trits (r:=4202) (m:=19683) grant296 grant294 grant295

theorem part_4202_6561 : Span 4202 6561 := trits (r:=4202) (m:=6561) part_4202_19683 grant297 grant298

theorem part_2015_2187 : Span 2015 2187 := trits (r:=2015) (m:=2187) grant293 part_4202_6561 grant299

theorem part_557_729 : Span 557 729 := trits (r:=557) (m:=729) grant291 grant292 part_2015_2187

theorem part_71_243 : Span 71 243 := trits (r:=71) (m:=243) part_71_729 part_314_729 part_557_729

theorem part_2582_6561 : Span 2582 6561 := trits (r:=2582) (m:=6561) grant308 grant309 grant307

theorem part_4769_6561 : Span 4769 6561 := trits (r:=4769) (m:=6561) grant5784 grant310 grant311

theorem part_395_2187 : Span 395 2187 := trits (r:=395) (m:=2187) grant312 part_2582_6561 part_4769_6561

theorem part_1853_6561 : Span 1853 6561 := trits (r:=1853) (m:=6561) grant319 grant317 grant318

theorem part_4040_6561 : Span 4040 6561 := trits (r:=4040) (m:=6561) grant5889 grant320 grant321

theorem part_6227_6561 : Span 6227 6561 := trits (r:=6227) (m:=6561) grant316 grant314 grant315

theorem part_1853_2187 : Span 1853 2187 := trits (r:=1853) (m:=2187) part_1853_6561 part_4040_6561 part_6227_6561

theorem part_395_729 : Span 395 729 := trits (r:=395) (m:=729) part_395_2187 grant313 part_1853_2187

theorem part_638_729 : Span 638 729 := trits (r:=638) (m:=729) grant323 grant324 grant322

theorem part_152_243 : Span 152 243 := trits (r:=152) (m:=243) grant325 part_395_729 part_638_729

theorem part_233_6561 : Span 233 6561 := trits (r:=233) (m:=6561) grant275 grant276 grant277

theorem part_11168_19683 : Span 11168 19683 := trits (r:=11168) (m:=19683) grant280 grant281 grant279

theorem part_4607_6561 : Span 4607 6561 := trits (r:=4607) (m:=6561) grant283 part_11168_19683 grant282

theorem part_233_2187 : Span 233 2187 := trits (r:=233) (m:=2187) part_233_6561 grant278 part_4607_6561

theorem part_1691_2187 : Span 1691 2187 := trits (r:=1691) (m:=2187) grant287 grant285 grant286

theorem part_233_729 : Span 233 729 := trits (r:=233) (m:=729) part_233_2187 grant284 part_1691_2187

theorem part_476_729 : Span 476 729 := trits (r:=476) (m:=729) grant289 grant290 grant288

theorem part_2906_6561 : Span 2906 6561 := trits (r:=2906) (m:=6561) grant266 grant267 grant268

theorem part_719_2187 : Span 719 2187 := trits (r:=719) (m:=2187) grant265 part_2906_6561 grant269

theorem part_5822_6561 : Span 5822 6561 := trits (r:=5822) (m:=6561) grant5861 grant270 grant271

theorem part_1448_2187 : Span 1448 2187 := trits (r:=1448) (m:=2187) grant272 grant273 part_5822_6561

theorem part_719_729 : Span 719 729 := trits (r:=719) (m:=729) part_719_2187 part_1448_2187 grant274

theorem part_233_243 : Span 233 243 := trits (r:=233) (m:=243) part_233_729 part_476_729 part_719_729

theorem part_71_81 : Span 71 81 := trits (r:=71) (m:=81) part_71_243 part_152_243 part_233_243

theorem part_17_27 : Span 17 27 := trits (r:=17) (m:=27) grant326 part_44_81 part_71_81

end CollatzConjecture.Row314Shared54Coupons
