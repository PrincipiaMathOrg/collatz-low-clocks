import Collatz.Community.Ledger.Row314Shared54Grants20B00
import Collatz.Community.Ledger.Row314Shared54Grants20B01
import Collatz.Community.Ledger.Row314Shared54Grants20B02
import Collatz.Community.Ledger.Row314Shared54Grants20B03
import Collatz.Community.Ledger.Row314Shared54Grants20B04
import Collatz.Community.Ledger.Row314Shared54Grants20B05
import Collatz.Community.Ledger.Row314Shared54Grants20B06
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Shared54Coupons
open Row314DirectAffineCoupons
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem part_1478_19683 : Span 1478 19683 := trits (r:=1478) (m:=19683) grant442 grant440 grant441

theorem part_1478_6561 : Span 1478 6561 := trits (r:=1478) (m:=6561) part_1478_19683 grant443 grant444

theorem part_3665_6561 : Span 3665 6561 := trits (r:=3665) (m:=6561) grant446 grant5905 grant445

theorem part_5852_6561 : Span 5852 6561 := trits (r:=5852) (m:=6561) grant437 grant438 grant439

theorem part_1478_2187 : Span 1478 2187 := trits (r:=1478) (m:=2187) part_1478_6561 part_3665_6561 part_5852_6561

theorem part_20_729 : Span 20 729 := trits (r:=20) (m:=729) grant5524 grant436 part_1478_2187

theorem part_263_2187 : Span 263 2187 := trits (r:=263) (m:=2187) grant5641 grant451 grant5649

theorem part_6095_6561 : Span 6095 6561 := trits (r:=6095) (m:=6561) grant450 grant449 grant5848

theorem part_1721_2187 : Span 1721 2187 := trits (r:=1721) (m:=2187) grant447 grant448 part_6095_6561

theorem part_263_729 : Span 263 729 := trits (r:=263) (m:=729) part_263_2187 grant452 part_1721_2187

theorem part_506_729 : Span 506 729 := trits (r:=506) (m:=729) grant433 grant434 grant435

theorem part_20_243 : Span 20 243 := trits (r:=20) (m:=243) part_20_729 part_263_729 part_506_729

theorem part_101_2187 : Span 101 2187 := trits (r:=101) (m:=2187) grant473 grant474 grant472

theorem part_830_6561 : Span 830 6561 := trits (r:=830) (m:=6561) grant481 grant5742 grant480

theorem part_3017_6561 : Span 3017 6561 := trits (r:=3017) (m:=6561) grant475 grant476 grant477

theorem part_5204_6561 : Span 5204 6561 := trits (r:=5204) (m:=6561) grant5759 grant479 grant478

theorem part_830_2187 : Span 830 2187 := trits (r:=830) (m:=2187) part_830_6561 part_3017_6561 part_5204_6561

theorem part_1559_2187 : Span 1559 2187 := trits (r:=1559) (m:=2187) grant470 grant471 grant469

theorem part_101_729 : Span 101 729 := trits (r:=101) (m:=729) part_101_2187 part_830_2187 part_1559_2187

theorem part_1802_2187 : Span 1802 2187 := trits (r:=1802) (m:=2187) grant5560 grant455 grant456

theorem part_344_729 : Span 344 729 := trits (r:=344) (m:=729) grant453 grant454 part_1802_2187

theorem part_7148_19683 : Span 7148 19683 := trits (r:=7148) (m:=19683) grant462 grant463 grant464

theorem part_587_6561 : Span 587 6561 := trits (r:=587) (m:=6561) grant466 part_7148_19683 grant465

theorem part_587_2187 : Span 587 2187 := trits (r:=587) (m:=2187) part_587_6561 grant467 grant461

theorem part_1316_2187 : Span 1316 2187 := trits (r:=1316) (m:=2187) grant5721 grant5642 grant468

theorem part_4232_6561 : Span 4232 6561 := trits (r:=4232) (m:=6561) grant458 grant459 grant460

theorem part_2045_2187 : Span 2045 2187 := trits (r:=2045) (m:=2187) grant5647 part_4232_6561 grant457

theorem part_587_729 : Span 587 729 := trits (r:=587) (m:=729) part_587_2187 part_1316_2187 part_2045_2187

theorem part_101_243 : Span 101 243 := trits (r:=101) (m:=243) part_101_729 part_344_729 part_587_729

theorem part_1640_2187 : Span 1640 2187 := trits (r:=1640) (m:=2187) grant428 grant429 grant430

theorem part_182_729 : Span 182 729 := trits (r:=182) (m:=729) grant427 grant5528 part_1640_2187

theorem part_425_729 : Span 425 729 := trits (r:=425) (m:=729) grant432 grant5514 grant431

theorem part_14519_19683 : Span 14519 19683 := trits (r:=14519) (m:=19683) grant426 grant424 grant425

theorem part_1397_6561 : Span 1397 6561 := trits (r:=1397) (m:=6561) grant422 grant423 part_14519_19683

theorem part_1397_2187 : Span 1397 2187 := trits (r:=1397) (m:=2187) part_1397_6561 grant420 grant421

theorem part_668_729 : Span 668 729 := trits (r:=668) (m:=729) grant419 part_1397_2187 grant5484

theorem part_182_243 : Span 182 243 := trits (r:=182) (m:=243) part_182_729 part_425_729 part_668_729

theorem part_20_81 : Span 20 81 := trits (r:=20) (m:=81) part_20_243 part_101_243 part_182_243

theorem part_47_729 : Span 47 729 := trits (r:=47) (m:=729) grant548 grant546 grant547

theorem part_3206_6561 : Span 3206 6561 := trits (r:=3206) (m:=6561) grant534 grant535 grant533

theorem part_1019_2187 : Span 1019 2187 := trits (r:=1019) (m:=2187) grant532 part_3206_6561 grant531

theorem part_1748_2187 : Span 1748 2187 := trits (r:=1748) (m:=2187) grant5687 grant528 grant529

theorem part_290_729 : Span 290 729 := trits (r:=290) (m:=729) grant530 part_1019_2187 part_1748_2187

theorem part_533_6561 : Span 533 6561 := trits (r:=533) (m:=6561) grant543 grant544 grant542

theorem part_533_2187 : Span 533 2187 := trits (r:=533) (m:=2187) part_533_6561 grant545 grant541

theorem part_1262_2187 : Span 1262 2187 := trits (r:=1262) (m:=2187) grant5544 grant536 grant537

theorem part_1991_2187 : Span 1991 2187 := trits (r:=1991) (m:=2187) grant539 grant540 grant538

theorem part_533_729 : Span 533 729 := trits (r:=533) (m:=729) part_533_2187 part_1262_2187 part_1991_2187

theorem part_47_243 : Span 47 243 := trits (r:=47) (m:=243) part_47_729 part_290_729 part_533_729

theorem part_3773_6561 : Span 3773 6561 := trits (r:=3773) (m:=6561) grant498 grant499 grant500

theorem part_1586_2187 : Span 1586 2187 := trits (r:=1586) (m:=2187) grant497 part_3773_6561 grant496

theorem part_128_729 : Span 128 729 := trits (r:=128) (m:=729) grant501 grant502 part_1586_2187

theorem part_15680_19683 : Span 15680 19683 := trits (r:=15680) (m:=19683) grant515 grant516 grant517

theorem part_2558_6561 : Span 2558 6561 := trits (r:=2558) (m:=6561) grant513 grant514 part_15680_19683

theorem part_11306_19683 : Span 11306 19683 := trits (r:=11306) (m:=19683) grant520 grant521 grant522

theorem part_4745_6561 : Span 4745 6561 := trits (r:=4745) (m:=6561) grant519 part_11306_19683 grant518

theorem part_371_2187 : Span 371 2187 := trits (r:=371) (m:=2187) grant523 part_2558_6561 part_4745_6561

theorem part_3287_6561 : Span 3287 6561 := trits (r:=3287) (m:=6561) grant510 grant511 grant509

theorem part_18596_19683 : Span 18596 19683 := trits (r:=18596) (m:=19683) grant506 grant507 grant505

theorem part_5474_6561 : Span 5474 6561 := trits (r:=5474) (m:=6561) grant503 grant504 part_18596_19683

theorem part_1100_2187 : Span 1100 2187 := trits (r:=1100) (m:=2187) grant508 part_3287_6561 part_5474_6561

theorem part_371_729 : Span 371 729 := trits (r:=371) (m:=729) part_371_2187 part_1100_2187 grant512

theorem part_3530_6561 : Span 3530 6561 := trits (r:=3530) (m:=6561) grant492 grant493 grant491

theorem part_1343_2187 : Span 1343 2187 := trits (r:=1343) (m:=2187) grant495 part_3530_6561 grant494

theorem part_2072_19683 : Span 2072 19683 := trits (r:=2072) (m:=19683) grant484 grant485 grant483

theorem part_2072_6561 : Span 2072 6561 := trits (r:=2072) (m:=6561) part_2072_19683 grant486 grant482

theorem part_10820_19683 : Span 10820 19683 := trits (r:=10820) (m:=19683) grant488 grant489 grant487

theorem part_4259_6561 : Span 4259 6561 := trits (r:=4259) (m:=6561) grant490 part_10820_19683 grant5792

theorem part_2072_2187 : Span 2072 2187 := trits (r:=2072) (m:=2187) part_2072_6561 part_4259_6561 grant5652

theorem part_614_729 : Span 614 729 := trits (r:=614) (m:=729) grant5531 part_1343_2187 part_2072_2187

theorem part_128_243 : Span 128 243 := trits (r:=128) (m:=243) part_128_729 part_371_729 part_614_729

theorem part_452_729 : Span 452 729 := trits (r:=452) (m:=729) grant525 grant526 grant524

theorem part_209_243 : Span 209 243 := trits (r:=209) (m:=243) grant527 part_452_729 grant5460

theorem part_47_81 : Span 47 81 := trits (r:=47) (m:=81) part_47_243 part_128_243 part_209_243

theorem part_803_2187 : Span 803 2187 := trits (r:=803) (m:=2187) grant356 grant357 grant358

theorem part_74_729 : Span 74 729 := trits (r:=74) (m:=729) grant5478 part_803_2187 grant359

theorem part_317_6561 : Span 317 6561 := trits (r:=317) (m:=6561) grant361 grant362 grant360

theorem part_2504_19683 : Span 2504 19683 := trits (r:=2504) (m:=19683) grant367 grant365 grant366

theorem part_2504_6561 : Span 2504 6561 := trits (r:=2504) (m:=6561) part_2504_19683 grant363 grant364

theorem part_4691_6561 : Span 4691 6561 := trits (r:=4691) (m:=6561) grant368 grant369 grant370

theorem part_317_2187 : Span 317 2187 := trits (r:=317) (m:=2187) part_317_6561 part_2504_6561 part_4691_6561

theorem part_1775_6561 : Span 1775 6561 := trits (r:=1775) (m:=6561) grant374 grant375 grant376

theorem part_1775_2187 : Span 1775 2187 := trits (r:=1775) (m:=2187) part_1775_6561 grant372 grant373

theorem part_317_729 : Span 317 729 := trits (r:=317) (m:=729) part_317_2187 grant371 part_1775_2187

theorem part_560_19683 : Span 560 19683 := trits (r:=560) (m:=19683) grant347 grant348 grant346

theorem part_7121_19683 : Span 7121 19683 := trits (r:=7121) (m:=19683) grant351 grant349 grant350

theorem part_13682_19683 : Span 13682 19683 := trits (r:=13682) (m:=19683) grant352 grant353 grant354

theorem part_560_6561 : Span 560 6561 := trits (r:=560) (m:=6561) part_560_19683 part_7121_19683 part_13682_19683

theorem part_560_2187 : Span 560 2187 := trits (r:=560) (m:=2187) part_560_6561 grant355 grant345

theorem part_15140_19683 : Span 15140 19683 := trits (r:=15140) (m:=19683) grant337 grant335 grant336

theorem part_2018_6561 : Span 2018 6561 := trits (r:=2018) (m:=6561) grant333 grant334 part_15140_19683

theorem part_4205_19683 : Span 4205 19683 := trits (r:=4205) (m:=19683) grant342 grant343 grant341

theorem part_17327_19683 : Span 17327 19683 := trits (r:=17327) (m:=19683) grant339 grant340 grant338

theorem part_4205_6561 : Span 4205 6561 := trits (r:=4205) (m:=6561) part_4205_19683 grant344 part_17327_19683

theorem part_12953_19683 : Span 12953 19683 := trits (r:=12953) (m:=19683) grant330 grant331 grant329

theorem part_6392_6561 : Span 6392 6561 := trits (r:=6392) (m:=6561) grant328 part_12953_19683 grant332

theorem part_2018_2187 : Span 2018 2187 := trits (r:=2018) (m:=2187) part_2018_6561 part_4205_6561 part_6392_6561

theorem part_560_729 : Span 560 729 := trits (r:=560) (m:=729) part_560_2187 grant5534 part_2018_2187

theorem part_74_243 : Span 74 243 := trits (r:=74) (m:=243) part_74_729 part_317_729 part_560_729

theorem part_398_6561 : Span 398 6561 := trits (r:=398) (m:=6561) grant397 grant5853 grant398

theorem part_2585_6561 : Span 2585 6561 := trits (r:=2585) (m:=6561) grant394 grant392 grant393

theorem part_4772_6561 : Span 4772 6561 := trits (r:=4772) (m:=6561) grant5836 grant395 grant396

theorem part_398_2187 : Span 398 2187 := trits (r:=398) (m:=2187) part_398_6561 part_2585_6561 part_4772_6561

theorem part_7688_19683 : Span 7688 19683 := trits (r:=7688) (m:=19683) grant379 grant380 grant378

theorem part_1127_6561 : Span 1127 6561 := trits (r:=1127) (m:=6561) grant382 part_7688_19683 grant381

theorem part_1127_2187 : Span 1127 2187 := trits (r:=1127) (m:=2187) part_1127_6561 grant5566 grant377

theorem part_1856_6561 : Span 1856 6561 := trits (r:=1856) (m:=6561) grant389 grant390 grant391

theorem part_4043_6561 : Span 4043 6561 := trits (r:=4043) (m:=6561) grant385 grant383 grant384

theorem part_6230_6561 : Span 6230 6561 := trits (r:=6230) (m:=6561) grant386 grant387 grant388

theorem part_1856_2187 : Span 1856 2187 := trits (r:=1856) (m:=2187) part_1856_6561 part_4043_6561 part_6230_6561

theorem part_398_729 : Span 398 729 := trits (r:=398) (m:=729) part_398_2187 part_1127_2187 part_1856_2187

theorem part_1370_6561 : Span 1370 6561 := trits (r:=1370) (m:=6561) grant407 grant408 grant406

theorem part_18866_19683 : Span 18866 19683 := trits (r:=18866) (m:=19683) grant403 grant401 grant402

theorem part_5744_6561 : Span 5744 6561 := trits (r:=5744) (m:=6561) grant404 grant405 part_18866_19683

theorem part_1370_2187 : Span 1370 2187 := trits (r:=1370) (m:=2187) part_1370_6561 grant400 part_5744_6561

theorem part_13034_19683 : Span 13034 19683 := trits (r:=13034) (m:=19683) grant411 grant412 grant413

theorem part_19595_19683 : Span 19595 19683 := trits (r:=19595) (m:=19683) grant415 grant416 grant414

theorem part_6473_6561 : Span 6473 6561 := trits (r:=6473) (m:=6561) grant417 part_13034_19683 part_19595_19683

theorem part_2099_2187 : Span 2099 2187 := trits (r:=2099) (m:=2187) grant409 grant410 part_6473_6561

theorem part_641_729 : Span 641 729 := trits (r:=641) (m:=729) grant399 part_1370_2187 part_2099_2187

theorem part_155_243 : Span 155 243 := trits (r:=155) (m:=243) grant418 part_398_729 part_641_729

theorem part_74_81 : Span 74 81 := trits (r:=74) (m:=81) part_74_243 part_155_243 grant327

theorem part_20_27 : Span 20 27 := trits (r:=20) (m:=27) part_20_81 part_47_81 part_74_81

end CollatzConjecture.Row314Shared54Coupons
