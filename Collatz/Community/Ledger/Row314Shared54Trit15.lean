import Collatz.Community.Ledger.Row314Shared54Grants15B00
import Collatz.Community.Ledger.Row314Shared54Grants15B01
import Collatz.Community.Ledger.Row314Shared54Grants15B02
import Collatz.Community.Ledger.Row314Shared54Grants15B03
import Collatz.Community.Ledger.Row314Shared54Grants15B04
import Collatz.Community.Ledger.Row314Shared54Grants15B05
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_258_6561 : Span 258 6561 := trits (r:=258) (m:=6561) grant2314 grant2315 grant2316

theorem part_2445_6561 : Span 2445 6561 := trits (r:=2445) (m:=6561) grant2318 grant2319 grant2317

theorem part_258_2187 : Span 258 2187 := trits (r:=258) (m:=2187) part_258_6561 part_2445_6561 grant2320

theorem part_1716_2187 : Span 1716 2187 := trits (r:=1716) (m:=2187) grant2311 grant2312 grant2313

theorem part_258_729 : Span 258 729 := trits (r:=258) (m:=729) part_258_2187 grant2321 part_1716_2187

theorem part_15_243 : Span 15 243 := trits (r:=15) (m:=243) grant2310 part_258_729 grant2322

theorem part_96_729 : Span 96 729 := trits (r:=96) (m:=729) grant2284 grant2285 grant2283

theorem part_339_729 : Span 339 729 := trits (r:=339) (m:=729) grant2280 grant5279 grant2281

theorem part_96_243 : Span 96 243 := trits (r:=96) (m:=243) part_96_729 part_339_729 grant2282

theorem part_3093_6561 : Span 3093 6561 := trits (r:=3093) (m:=6561) grant2287 grant2288 grant2289

theorem part_906_2187 : Span 906 2187 := trits (r:=906) (m:=2187) grant5626 part_3093_6561 grant2290

theorem part_1635_2187 : Span 1635 2187 := trits (r:=1635) (m:=2187) grant2291 grant2292 grant2293

theorem part_177_729 : Span 177 729 := trits (r:=177) (m:=729) grant2286 part_906_2187 part_1635_2187

theorem part_1149_6561 : Span 1149 6561 := trits (r:=1149) (m:=6561) grant2296 grant2297 grant2295

theorem part_3336_6561 : Span 3336 6561 := trits (r:=3336) (m:=6561) grant2300 grant2298 grant2299

theorem part_1149_2187 : Span 1149 2187 := trits (r:=1149) (m:=2187) part_1149_6561 part_3336_6561 grant2301

theorem part_420_729 : Span 420 729 := trits (r:=420) (m:=729) grant5468 part_1149_2187 grant2294

theorem part_663_2187 : Span 663 2187 := trits (r:=663) (m:=2187) grant2308 grant5617 grant2309

theorem part_1392_2187 : Span 1392 2187 := trits (r:=1392) (m:=2187) grant2304 grant2302 grant2303

theorem part_2121_2187 : Span 2121 2187 := trits (r:=2121) (m:=2187) grant2305 grant2306 grant2307

theorem part_663_729 : Span 663 729 := trits (r:=663) (m:=729) part_663_2187 part_1392_2187 part_2121_2187

theorem part_177_243 : Span 177 243 := trits (r:=177) (m:=243) part_177_729 part_420_729 part_663_729

theorem part_15_81 : Span 15 81 := trits (r:=15) (m:=81) part_15_243 part_96_243 part_177_243

theorem part_771_2187 : Span 771 2187 := trits (r:=771) (m:=2187) grant2366 grant2367 grant2368

theorem part_5874_19683 : Span 5874 19683 := trits (r:=5874) (m:=19683) grant2373 grant2371 grant2372

theorem part_5874_6561 : Span 5874 6561 := trits (r:=5874) (m:=6561) part_5874_19683 grant2369 grant2370

theorem part_1500_2187 : Span 1500 2187 := trits (r:=1500) (m:=2187) grant2374 grant2375 part_5874_6561

theorem part_42_729 : Span 42 729 := trits (r:=42) (m:=729) grant2376 part_771_2187 part_1500_2187

theorem part_13407_19683 : Span 13407 19683 := trits (r:=13407) (m:=19683) grant2339 grant2340 grant2341

theorem part_285_6561 : Span 285 6561 := trits (r:=285) (m:=6561) grant2342 grant2338 part_13407_19683

theorem part_285_2187 : Span 285 2187 := trits (r:=285) (m:=2187) part_285_6561 grant2343 grant2344

theorem part_5388_19683 : Span 5388 19683 := trits (r:=5388) (m:=19683) grant2345 grant2346 grant2347

theorem part_5388_6561 : Span 5388 6561 := trits (r:=5388) (m:=6561) part_5388_19683 grant2348 grant2349

theorem part_1014_2187 : Span 1014 2187 := trits (r:=1014) (m:=2187) grant2350 grant2351 part_5388_6561

theorem part_1743_19683 : Span 1743 19683 := trits (r:=1743) (m:=19683) grant2329 grant2327 grant2328

theorem part_8304_19683 : Span 8304 19683 := trits (r:=8304) (m:=19683) grant2324 grant2325 grant2323

theorem part_1743_6561 : Span 1743 6561 := trits (r:=1743) (m:=6561) part_1743_19683 part_8304_19683 grant2326

theorem part_10491_19683 : Span 10491 19683 := trits (r:=10491) (m:=19683) grant2333 grant2331 grant2332

theorem part_3930_6561 : Span 3930 6561 := trits (r:=3930) (m:=6561) grant2330 part_10491_19683 grant2334

theorem part_6117_6561 : Span 6117 6561 := trits (r:=6117) (m:=6561) grant2336 grant2337 grant2335

theorem part_1743_2187 : Span 1743 2187 := trits (r:=1743) (m:=2187) part_1743_6561 part_3930_6561 part_6117_6561

theorem part_285_729 : Span 285 729 := trits (r:=285) (m:=729) part_285_2187 part_1014_2187 part_1743_2187

theorem part_528_19683 : Span 528 19683 := trits (r:=528) (m:=19683) grant2361 grant2362 grant2363

theorem part_528_6561 : Span 528 6561 := trits (r:=528) (m:=6561) part_528_19683 grant2364 grant2360

theorem part_11463_19683 : Span 11463 19683 := trits (r:=11463) (m:=19683) grant2358 grant2359 grant2357

theorem part_4902_6561 : Span 4902 6561 := trits (r:=4902) (m:=6561) grant5816 part_11463_19683 grant2356

theorem part_528_2187 : Span 528 2187 := trits (r:=528) (m:=2187) part_528_6561 grant2365 part_4902_6561

theorem part_1257_2187 : Span 1257 2187 := trits (r:=1257) (m:=2187) grant2352 grant2353 grant2354

theorem part_528_729 : Span 528 729 := trits (r:=528) (m:=729) part_528_2187 part_1257_2187 grant2355

theorem part_42_243 : Span 42 243 := trits (r:=42) (m:=243) part_42_729 part_285_729 part_528_729

theorem part_1095_6561 : Span 1095 6561 := trits (r:=1095) (m:=6561) grant2379 grant2380 grant2381

theorem part_1095_2187 : Span 1095 2187 := trits (r:=1095) (m:=2187) part_1095_6561 grant2382 grant2378

theorem part_19320_19683 : Span 19320 19683 := trits (r:=19320) (m:=19683) grant2385 grant2386 grant2384

theorem part_6198_6561 : Span 6198 6561 := trits (r:=6198) (m:=6561) grant2387 grant2388 part_19320_19683

theorem part_1824_2187 : Span 1824 2187 := trits (r:=1824) (m:=2187) grant2389 grant2383 part_6198_6561

theorem part_366_729 : Span 366 729 := trits (r:=366) (m:=729) grant2390 part_1095_2187 part_1824_2187

theorem part_5712_6561 : Span 5712 6561 := trits (r:=5712) (m:=6561) grant2395 grant2393 grant2394

theorem part_1338_2187 : Span 1338 2187 := trits (r:=1338) (m:=2187) grant5659 grant2392 part_5712_6561

theorem part_2067_6561 : Span 2067 6561 := trits (r:=2067) (m:=6561) grant2397 grant2398 grant2396

theorem part_2067_2187 : Span 2067 2187 := trits (r:=2067) (m:=2187) part_2067_6561 grant2399 grant2400

theorem part_609_729 : Span 609 729 := trits (r:=609) (m:=729) grant2391 part_1338_2187 part_2067_2187

theorem part_123_243 : Span 123 243 := trits (r:=123) (m:=243) grant2377 part_366_729 part_609_729

theorem part_204_2187 : Span 204 2187 := trits (r:=204) (m:=2187) grant2433 grant2434 grant2435

theorem part_933_19683 : Span 933 19683 := trits (r:=933) (m:=19683) grant2420 grant2421 grant2419

theorem part_933_6561 : Span 933 6561 := trits (r:=933) (m:=6561) part_933_19683 grant2422 grant2423

theorem part_5307_6561 : Span 5307 6561 := trits (r:=5307) (m:=6561) grant5857 grant2417 grant2418

theorem part_933_2187 : Span 933 2187 := trits (r:=933) (m:=2187) part_933_6561 grant2416 part_5307_6561

theorem part_16971_19683 : Span 16971 19683 := trits (r:=16971) (m:=19683) grant2428 grant2429 grant2427

theorem part_3849_6561 : Span 3849 6561 := trits (r:=3849) (m:=6561) grant2425 grant2426 part_16971_19683

theorem part_6036_6561 : Span 6036 6561 := trits (r:=6036) (m:=6561) grant2431 grant2432 grant2430

theorem part_1662_2187 : Span 1662 2187 := trits (r:=1662) (m:=2187) grant2424 part_3849_6561 part_6036_6561

theorem part_204_729 : Span 204 729 := trits (r:=204) (m:=729) part_204_2187 part_933_2187 part_1662_2187

theorem part_2634_6561 : Span 2634 6561 := trits (r:=2634) (m:=6561) grant2436 grant2437 grant2438

theorem part_447_2187 : Span 447 2187 := trits (r:=447) (m:=2187) grant2440 part_2634_6561 grant2439

theorem part_1905_2187 : Span 1905 2187 := trits (r:=1905) (m:=2187) grant5549 grant2443 grant2442

theorem part_447_729 : Span 447 729 := trits (r:=447) (m:=729) part_447_2187 grant2441 part_1905_2187

theorem part_2877_6561 : Span 2877 6561 := trits (r:=2877) (m:=6561) grant2412 grant2410 grant2411

theorem part_5064_6561 : Span 5064 6561 := trits (r:=5064) (m:=6561) grant2413 grant2414 grant2415

theorem part_690_2187 : Span 690 2187 := trits (r:=690) (m:=2187) grant2409 part_2877_6561 part_5064_6561

theorem part_6522_19683 : Span 6522 19683 := trits (r:=6522) (m:=19683) grant2404 grant2405 grant2406

theorem part_6522_6561 : Span 6522 6561 := trits (r:=6522) (m:=6561) part_6522_19683 grant2407 grant2408

theorem part_2148_2187 : Span 2148 2187 := trits (r:=2148) (m:=2187) grant2402 grant2403 part_6522_6561

theorem part_690_729 : Span 690 729 := trits (r:=690) (m:=729) part_690_2187 grant2401 part_2148_2187

theorem part_204_243 : Span 204 243 := trits (r:=204) (m:=243) part_204_729 part_447_729 part_690_729

theorem part_42_81 : Span 42 81 := trits (r:=42) (m:=81) part_42_243 part_123_243 part_204_243

theorem part_312_19683 : Span 312 19683 := trits (r:=312) (m:=19683) grant2463 grant2464 grant2462

theorem part_312_6561 : Span 312 6561 := trits (r:=312) (m:=6561) part_312_19683 grant5744 grant2461

theorem part_312_2187 : Span 312 2187 := trits (r:=312) (m:=2187) part_312_6561 grant2465 grant5548

theorem part_3228_6561 : Span 3228 6561 := trits (r:=3228) (m:=6561) grant2468 grant2469 grant5765

theorem part_1041_2187 : Span 1041 2187 := trits (r:=1041) (m:=2187) grant2467 part_3228_6561 grant2466

theorem part_312_729 : Span 312 729 := trits (r:=312) (m:=729) part_312_2187 part_1041_2187 grant2470

theorem part_3471_6561 : Span 3471 6561 := trits (r:=3471) (m:=6561) grant2473 grant2474 grant2475

theorem part_5658_19683 : Span 5658 19683 := trits (r:=5658) (m:=19683) grant2477 grant2478 grant2479

theorem part_12219_19683 : Span 12219 19683 := trits (r:=12219) (m:=19683) grant2481 grant2482 grant2480

theorem part_5658_6561 : Span 5658 6561 := trits (r:=5658) (m:=6561) part_5658_19683 part_12219_19683 grant2476

theorem part_1284_2187 : Span 1284 2187 := trits (r:=1284) (m:=2187) grant2483 part_3471_6561 part_5658_6561

theorem part_555_729 : Span 555 729 := trits (r:=555) (m:=729) grant2472 part_1284_2187 grant2471

theorem part_69_243 : Span 69 243 := trits (r:=69) (m:=243) grant5454 part_312_729 part_555_729

theorem part_2823_6561 : Span 2823 6561 := trits (r:=2823) (m:=6561) grant2487 grant2488 grant2486

theorem part_636_2187 : Span 636 2187 := trits (r:=636) (m:=2187) grant2485 part_2823_6561 grant2484

theorem part_636_729 : Span 636 729 := trits (r:=636) (m:=729) part_636_2187 grant2489 grant2490

theorem part_150_243 : Span 150 243 := trits (r:=150) (m:=243) grant2491 grant2492 part_636_729

theorem part_11409_19683 : Span 11409 19683 := trits (r:=11409) (m:=19683) grant2447 grant2448 grant2449

theorem part_4848_6561 : Span 4848 6561 := trits (r:=4848) (m:=6561) grant2446 part_11409_19683 grant2450

theorem part_474_2187 : Span 474 2187 := trits (r:=474) (m:=2187) grant2451 grant2445 part_4848_6561

theorem part_3390_19683 : Span 3390 19683 := trits (r:=3390) (m:=19683) grant2453 grant2454 grant2455

theorem part_3390_6561 : Span 3390 6561 := trits (r:=3390) (m:=6561) part_3390_19683 grant2456 grant2457

theorem part_1203_2187 : Span 1203 2187 := trits (r:=1203) (m:=2187) grant2452 part_3390_6561 grant2458

theorem part_474_729 : Span 474 729 := trits (r:=474) (m:=729) part_474_2187 part_1203_2187 grant2459

theorem part_231_243 : Span 231 243 := trits (r:=231) (m:=243) grant2444 part_474_729 grant2460

theorem part_69_81 : Span 69 81 := trits (r:=69) (m:=81) part_69_243 part_150_243 part_231_243

theorem part_15_27 : Span 15 27 := trits (r:=15) (m:=27) part_15_81 part_42_81 part_69_81

end CollatzConjecture.Row314Shared54Coupons
