import Collatz.Community.Ledger.Row314Shared54Grants12B00
import Collatz.Community.Ledger.Row314Shared54Grants12B01
import Collatz.Community.Ledger.Row314Shared54Grants12B02
import Collatz.Community.Ledger.Row314Shared54Grants12B03
import Collatz.Community.Ledger.Row314Shared54Grants12B04
import Collatz.Community.Ledger.Row314Shared54Grants12B05
import Collatz.Community.Ledger.Row314Shared54Grants12B06
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_741_19683 : Span 741 19683 := trits (r:=741) (m:=19683) grant5443 grant5922 grant5438

theorem part_741_6561 : Span 741 6561 := trits (r:=741) (m:=6561) part_741_19683 grant5410 grant5418

theorem part_2928_6561 : Span 2928 6561 := trits (r:=2928) (m:=6561) grant3364 grant3362 grant3363

theorem part_741_2187 : Span 741 2187 := trits (r:=741) (m:=2187) part_741_6561 part_2928_6561 grant3365

theorem part_12_729 : Span 12 729 := trits (r:=12) (m:=729) grant3361 part_741_2187 grant3360

theorem part_255_6561 : Span 255 6561 := trits (r:=255) (m:=6561) grant3379 grant3380 grant3378

theorem part_4629_6561 : Span 4629 6561 := trits (r:=4629) (m:=6561) grant3376 grant3377 grant3375

theorem part_255_2187 : Span 255 2187 := trits (r:=255) (m:=2187) part_255_6561 grant3374 part_4629_6561

theorem part_984_6561 : Span 984 6561 := trits (r:=984) (m:=6561) grant3366 grant3367 grant3368

theorem part_984_2187 : Span 984 2187 := trits (r:=984) (m:=2187) part_984_6561 grant3369 grant5680

theorem part_3900_6561 : Span 3900 6561 := trits (r:=3900) (m:=6561) grant3370 grant3371 grant3372

theorem part_19209_19683 : Span 19209 19683 := trits (r:=19209) (m:=19683) grant5429 grant5404 grant5913

theorem part_6087_6561 : Span 6087 6561 := trits (r:=6087) (m:=6561) grant5417 grant5401 part_19209_19683

theorem part_1713_2187 : Span 1713 2187 := trits (r:=1713) (m:=2187) grant3373 part_3900_6561 part_6087_6561

theorem part_255_729 : Span 255 729 := trits (r:=255) (m:=729) part_255_2187 part_984_2187 part_1713_2187

theorem part_498_19683 : Span 498 19683 := trits (r:=498) (m:=19683) grant3385 grant3386 grant3387

theorem part_498_6561 : Span 498 6561 := trits (r:=498) (m:=6561) part_498_19683 grant3388 grant3384

theorem part_2685_6561 : Span 2685 6561 := trits (r:=2685) (m:=6561) grant3391 grant3389 grant3390

theorem part_4872_6561 : Span 4872 6561 := trits (r:=4872) (m:=6561) grant3382 grant3383 grant3381

theorem part_498_2187 : Span 498 2187 := trits (r:=498) (m:=2187) part_498_6561 part_2685_6561 part_4872_6561

theorem part_1227_2187 : Span 1227 2187 := trits (r:=1227) (m:=2187) grant3394 grant3392 grant3393

theorem part_1956_2187 : Span 1956 2187 := trits (r:=1956) (m:=2187) grant3395 grant3396 grant3397

theorem part_498_729 : Span 498 729 := trits (r:=498) (m:=729) part_498_2187 part_1227_2187 part_1956_2187

theorem part_12_243 : Span 12 243 := trits (r:=12) (m:=243) part_12_729 part_255_729 part_498_729

theorem part_822_2187 : Span 822 2187 := trits (r:=822) (m:=2187) grant3330 grant3328 grant3329

theorem part_93_729 : Span 93 729 := trits (r:=93) (m:=729) grant5533 part_822_2187 grant3331

theorem part_2523_6561 : Span 2523 6561 := trits (r:=2523) (m:=6561) grant3320 grant3321 grant3322

theorem part_4710_6561 : Span 4710 6561 := trits (r:=4710) (m:=6561) grant3324 grant3325 grant3323

theorem part_336_2187 : Span 336 2187 := trits (r:=336) (m:=2187) grant3326 part_2523_6561 part_4710_6561

theorem part_1794_2187 : Span 1794 2187 := trits (r:=1794) (m:=2187) grant3319 grant3317 grant3318

theorem part_336_729 : Span 336 729 := trits (r:=336) (m:=729) part_336_2187 grant5532 part_1794_2187

theorem part_93_243 : Span 93 243 := trits (r:=93) (m:=243) part_93_729 part_336_729 grant3327

theorem part_174_729 : Span 174 729 := trits (r:=174) (m:=729) grant3333 grant3334 grant3332

theorem part_6978_19683 : Span 6978 19683 := trits (r:=6978) (m:=19683) grant3343 grant3341 grant3342

theorem part_417_6561 : Span 417 6561 := trits (r:=417) (m:=6561) grant3340 part_6978_19683 grant3339

theorem part_2604_19683 : Span 2604 19683 := trits (r:=2604) (m:=19683) grant3348 grant3346 grant3347

theorem part_2604_6561 : Span 2604 6561 := trits (r:=2604) (m:=6561) part_2604_19683 grant3344 grant3345

theorem part_417_2187 : Span 417 2187 := trits (r:=417) (m:=2187) part_417_6561 part_2604_6561 grant3338

theorem part_1146_2187 : Span 1146 2187 := trits (r:=1146) (m:=2187) grant5596 grant3335 grant3336

theorem part_417_729 : Span 417 729 := trits (r:=417) (m:=729) part_417_2187 part_1146_2187 grant3337

theorem part_660_6561 : Span 660 6561 := trits (r:=660) (m:=6561) grant5741 grant3350 grant3349

theorem part_660_2187 : Span 660 2187 := trits (r:=660) (m:=2187) part_660_6561 grant3351 grant3352

theorem part_2118_6561 : Span 2118 6561 := trits (r:=2118) (m:=6561) grant3357 grant3358 grant3359

theorem part_4305_6561 : Span 4305 6561 := trits (r:=4305) (m:=6561) grant3355 grant3353 grant3354

theorem part_2118_2187 : Span 2118 2187 := trits (r:=2118) (m:=2187) part_2118_6561 part_4305_6561 grant3356

theorem part_660_729 : Span 660 729 := trits (r:=660) (m:=729) part_660_2187 grant5506 part_2118_2187

theorem part_174_243 : Span 174 243 := trits (r:=174) (m:=243) part_174_729 part_417_729 part_660_729

theorem part_12_81 : Span 12 81 := trits (r:=12) (m:=81) part_12_243 part_93_243 part_174_243

theorem part_120_2187 : Span 120 2187 := trits (r:=120) (m:=2187) grant3234 grant3235 grant3236

theorem part_849_2187 : Span 849 2187 := trits (r:=849) (m:=2187) grant3230 grant3228 grant3229

theorem part_1578_2187 : Span 1578 2187 := trits (r:=1578) (m:=2187) grant3231 grant3232 grant3233

theorem part_120_729 : Span 120 729 := trits (r:=120) (m:=729) part_120_2187 part_849_2187 part_1578_2187

theorem part_606_729 : Span 606 729 := trits (r:=606) (m:=729) grant3239 grant3240 grant3238

theorem part_120_243 : Span 120 243 := trits (r:=120) (m:=243) part_120_729 grant3237 part_606_729

theorem part_2388_6561 : Span 2388 6561 := trits (r:=2388) (m:=6561) grant3217 grant3215 grant3216

theorem part_201_2187 : Span 201 2187 := trits (r:=201) (m:=2187) grant3214 part_2388_6561 grant3218

theorem part_5304_6561 : Span 5304 6561 := trits (r:=5304) (m:=6561) grant3221 grant3219 grant3220

theorem part_930_2187 : Span 930 2187 := trits (r:=930) (m:=2187) grant3222 grant3223 part_5304_6561

theorem part_1659_2187 : Span 1659 2187 := trits (r:=1659) (m:=2187) grant3226 grant3224 grant3225

theorem part_201_729 : Span 201 729 := trits (r:=201) (m:=729) part_201_2187 part_930_2187 part_1659_2187

theorem part_2631_6561 : Span 2631 6561 := trits (r:=2631) (m:=6561) grant3201 grant3202 grant3200

theorem part_4818_6561 : Span 4818 6561 := trits (r:=4818) (m:=6561) grant3197 grant5794 grant3198

theorem part_444_2187 : Span 444 2187 := trits (r:=444) (m:=2187) grant3199 part_2631_6561 part_4818_6561

theorem part_1173_2187 : Span 1173 2187 := trits (r:=1173) (m:=2187) grant3191 grant3192 grant3193

theorem part_15024_19683 : Span 15024 19683 := trits (r:=15024) (m:=19683) grant5402 grant5403 grant5423

theorem part_1902_6561 : Span 1902 6561 := trits (r:=1902) (m:=6561) grant5810 grant5835 part_15024_19683

theorem part_45642_59049 : Span 45642 59049 := trits (r:=45642) (m:=59049) grant5985 grant5986 grant5984

theorem part_6276_19683 : Span 6276 19683 := trits (r:=6276) (m:=19683) grant5987 grant5911 part_45642_59049

theorem part_6276_6561 : Span 6276 6561 := trits (r:=6276) (m:=6561) part_6276_19683 grant3194 grant3195

theorem part_1902_2187 : Span 1902 2187 := trits (r:=1902) (m:=2187) part_1902_6561 grant3196 part_6276_6561

theorem part_444_729 : Span 444 729 := trits (r:=444) (m:=729) part_444_2187 part_1173_2187 part_1902_2187

theorem part_687_2187 : Span 687 2187 := trits (r:=687) (m:=2187) grant3203 grant3204 grant3205

theorem part_1416_6561 : Span 1416 6561 := trits (r:=1416) (m:=6561) grant3208 grant3209 grant3207

theorem part_1416_2187 : Span 1416 2187 := trits (r:=1416) (m:=2187) part_1416_6561 grant3210 grant3206

theorem part_2145_2187 : Span 2145 2187 := trits (r:=2145) (m:=2187) grant3213 grant3211 grant3212

theorem part_687_729 : Span 687 729 := trits (r:=687) (m:=729) part_687_2187 part_1416_2187 part_2145_2187

theorem part_201_243 : Span 201 243 := trits (r:=201) (m:=243) part_201_729 part_444_729 part_687_729

theorem part_39_81 : Span 39 81 := trits (r:=39) (m:=81) grant3227 part_120_243 part_201_243

theorem part_66_729 : Span 66 729 := trits (r:=66) (m:=729) grant5486 grant5462 grant3294

theorem part_309_2187 : Span 309 2187 := trits (r:=309) (m:=2187) grant3306 grant5595 grant3305

theorem part_3225_19683 : Span 3225 19683 := trits (r:=3225) (m:=19683) grant3314 grant3312 grant3313

theorem part_16347_19683 : Span 16347 19683 := trits (r:=16347) (m:=19683) grant3311 grant3309 grant3310

theorem part_3225_6561 : Span 3225 6561 := trits (r:=3225) (m:=6561) part_3225_19683 grant3308 part_16347_19683

theorem part_1038_2187 : Span 1038 2187 := trits (r:=1038) (m:=2187) grant3307 part_3225_6561 grant3315

theorem part_1767_6561 : Span 1767 6561 := trits (r:=1767) (m:=6561) grant3304 grant3302 grant3303

theorem part_38946_59049 : Span 38946 59049 := trits (r:=38946) (m:=59049) grant5273 grant3299 grant3298

theorem part_19263_19683 : Span 19263 19683 := trits (r:=19263) (m:=19683) grant3297 part_38946_59049 grant3300

theorem part_6141_6561 : Span 6141 6561 := trits (r:=6141) (m:=6561) grant3301 grant3296 part_19263_19683

theorem part_1767_2187 : Span 1767 2187 := trits (r:=1767) (m:=2187) part_1767_6561 grant3295 part_6141_6561

theorem part_309_729 : Span 309 729 := trits (r:=309) (m:=729) part_309_2187 part_1038_2187 part_1767_2187

theorem part_66_243 : Span 66 243 := trits (r:=66) (m:=243) part_66_729 part_309_729 grant3316

theorem part_876_2187 : Span 876 2187 := trits (r:=876) (m:=2187) grant3274 grant3275 grant3273

theorem part_1605_2187 : Span 1605 2187 := trits (r:=1605) (m:=2187) grant5690 grant3270 grant3271

theorem part_147_729 : Span 147 729 := trits (r:=147) (m:=729) grant3272 part_876_2187 part_1605_2187

theorem part_390_6561 : Span 390 6561 := trits (r:=390) (m:=6561) grant5736 grant3243 grant3244

theorem part_390_2187 : Span 390 2187 := trits (r:=390) (m:=2187) part_390_6561 grant3241 grant3242

theorem part_3306_6561 : Span 3306 6561 := trits (r:=3306) (m:=6561) grant3248 grant3246 grant3247

theorem part_1119_2187 : Span 1119 2187 := trits (r:=1119) (m:=2187) grant3245 part_3306_6561 grant3249

theorem part_14970_19683 : Span 14970 19683 := trits (r:=14970) (m:=19683) grant3260 grant3258 grant3259

theorem part_1848_6561 : Span 1848 6561 := trits (r:=1848) (m:=6561) grant3261 grant3257 part_14970_19683

theorem part_10596_19683 : Span 10596 19683 := trits (r:=10596) (m:=19683) grant3265 grant3263 grant3264

theorem part_4035_6561 : Span 4035 6561 := trits (r:=4035) (m:=6561) grant3262 part_10596_19683 grant5829

theorem part_6222_19683 : Span 6222 19683 := trits (r:=6222) (m:=19683) grant3256 grant3254 grant3255

theorem part_12783_19683 : Span 12783 19683 := trits (r:=12783) (m:=19683) grant3251 grant3252 grant3250

theorem part_6222_6561 : Span 6222 6561 := trits (r:=6222) (m:=6561) part_6222_19683 part_12783_19683 grant3253

theorem part_1848_2187 : Span 1848 2187 := trits (r:=1848) (m:=2187) part_1848_6561 part_4035_6561 part_6222_6561

theorem part_390_729 : Span 390 729 := trits (r:=390) (m:=729) part_390_2187 part_1119_2187 part_1848_2187

theorem part_1362_2187 : Span 1362 2187 := trits (r:=1362) (m:=2187) grant3268 grant3269 grant3267

theorem part_633_729 : Span 633 729 := trits (r:=633) (m:=729) grant3266 part_1362_2187 grant5503

theorem part_147_243 : Span 147 243 := trits (r:=147) (m:=243) part_147_729 part_390_729 part_633_729

theorem part_471_6561 : Span 471 6561 := trits (r:=471) (m:=6561) grant3291 grant3289 grant3290

theorem part_471_2187 : Span 471 2187 := trits (r:=471) (m:=2187) part_471_6561 grant3292 grant3288

theorem part_1929_19683 : Span 1929 19683 := trits (r:=1929) (m:=19683) grant3285 grant3286 grant3284

theorem part_1929_6561 : Span 1929 6561 := trits (r:=1929) (m:=6561) part_1929_19683 grant3282 grant3283

theorem part_6303_19683 : Span 6303 19683 := trits (r:=6303) (m:=19683) grant3280 grant3281 grant3279

theorem part_6303_6561 : Span 6303 6561 := trits (r:=6303) (m:=6561) part_6303_19683 grant3277 grant3278

theorem part_1929_2187 : Span 1929 2187 := trits (r:=1929) (m:=2187) part_1929_6561 grant3287 part_6303_6561

theorem part_471_729 : Span 471 729 := trits (r:=471) (m:=729) part_471_2187 grant3293 part_1929_2187

theorem part_228_243 : Span 228 243 := trits (r:=228) (m:=243) grant3276 part_471_729 grant5457

theorem part_66_81 : Span 66 81 := trits (r:=66) (m:=81) part_66_243 part_147_243 part_228_243

theorem part_12_27 : Span 12 27 := trits (r:=12) (m:=27) part_12_81 part_39_81 part_66_81

end CollatzConjecture.Row314Shared54Coupons
