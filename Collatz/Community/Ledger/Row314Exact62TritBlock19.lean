import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants12
import Collatz.Community.Ledger.Row314Exact62Grants13
import Collatz.Community.Ledger.Row314Exact62Grants14
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_19_729 (k : ℕ) : Options (19+729*k) := @signedAt 19 729 19 81 19 729 coupon480 coupon481 0 9 0 1 rfl rfl rfl rfl k

theorem cell_262_2187 (k : ℕ) : Options (262+2187*k) := @directAt 262 2187 262 2187 coupon482 0 1 rfl rfl k

theorem cell_991_2187 (k : ℕ) : Options (991+2187*k) := @directAt 991 2187 991 2187 coupon483 0 1 rfl rfl k

theorem cell_1720_2187 (k : ℕ) : Options (1720+2187*k) := @signedAt 1720 2187 19 81 1720 2187 coupon480 coupon484 21 27 0 1 rfl rfl rfl rfl k

theorem cell_262_729 : ∀ k, Options (262+729*k) :=
  split (r:=262) (m:=729) cell_262_2187 cell_991_2187 cell_1720_2187

theorem cell_505_729 (k : ℕ) : Options (505+729*k) := @directAt 505 729 505 729 coupon485 0 1 rfl rfl k

theorem cell_19_243 : ∀ k, Options (19+243*k) :=
  split (r:=19) (m:=243) cell_19_729 cell_262_729 cell_505_729

theorem cell_100_729 (k : ℕ) : Options (100+729*k) := @signedAt 100 729 19 81 100 729 coupon480 coupon486 1 9 0 1 rfl rfl rfl rfl k

theorem cell_343_729 (k : ℕ) : Options (343+729*k) := @signedAt 343 729 19 81 343 729 coupon480 coupon487 4 9 0 1 rfl rfl rfl rfl k

theorem cell_586_729 (k : ℕ) : Options (586+729*k) := @signedAt 586 729 19 81 586 729 coupon480 coupon488 7 9 0 1 rfl rfl rfl rfl k

theorem cell_100_243 : ∀ k, Options (100+243*k) :=
  split (r:=100) (m:=243) cell_100_729 cell_343_729 cell_586_729

theorem cell_181_729 (k : ℕ) : Options (181+729*k) := @signedAt 181 729 19 81 181 729 coupon480 coupon489 2 9 0 1 rfl rfl rfl rfl k

theorem cell_424_2187 (k : ℕ) : Options (424+2187*k) := @directAt 424 2187 424 2187 coupon490 0 1 rfl rfl k

theorem cell_1153_6561 (k : ℕ) : Options (1153+6561*k) := @directAt 1153 6561 1153 6561 coupon491 0 1 rfl rfl k

theorem cell_3340_6561 (k : ℕ) : Options (3340+6561*k) := @directAt 3340 6561 3340 6561 coupon492 0 1 rfl rfl k

theorem cell_5527_6561 (k : ℕ) : Options (5527+6561*k) := @directAt 5527 6561 5527 6561 coupon493 0 1 rfl rfl k

theorem cell_1153_2187 : ∀ k, Options (1153+2187*k) :=
  split (r:=1153) (m:=2187) cell_1153_6561 cell_3340_6561 cell_5527_6561

theorem cell_1882_2187 (k : ℕ) : Options (1882+2187*k) := @directAt 1882 2187 1882 2187 coupon494 0 1 rfl rfl k

theorem cell_424_729 : ∀ k, Options (424+729*k) :=
  split (r:=424) (m:=729) cell_424_2187 cell_1153_2187 cell_1882_2187

theorem cell_667_2187 (k : ℕ) : Options (667+2187*k) := @signedAt 667 2187 19 81 667 2187 coupon480 coupon495 8 27 0 1 rfl rfl rfl rfl k

theorem cell_1396_2187 (k : ℕ) : Options (1396+2187*k) := @directAt 1396 2187 1396 2187 coupon496 0 1 rfl rfl k

theorem cell_2125_2187 (k : ℕ) : Options (2125+2187*k) := @signedAt 2125 2187 19 81 2125 2187 coupon480 coupon497 26 27 0 1 rfl rfl rfl rfl k

theorem cell_667_729 : ∀ k, Options (667+729*k) :=
  split (r:=667) (m:=729) cell_667_2187 cell_1396_2187 cell_2125_2187

theorem cell_181_243 : ∀ k, Options (181+243*k) :=
  split (r:=181) (m:=243) cell_181_729 cell_424_729 cell_667_729

theorem cell_19_81 : ∀ k, Options (19+81*k) :=
  split (r:=19) (m:=81) cell_19_243 cell_100_243 cell_181_243

theorem cell_46_729 (k : ℕ) : Options (46+729*k) := @signedAt 46 729 46 729 46 729 coupon498 coupon499 0 1 0 1 rfl rfl rfl rfl k

theorem cell_289_6561 (k : ℕ) : Options (289+6561*k) := @signedAt 289 6561 289 729 289 6561 coupon500 coupon501 0 9 0 1 rfl rfl rfl rfl k

theorem cell_2476_19683 (k : ℕ) : Options (2476+19683*k) := @directAt 2476 19683 2476 19683 coupon502 0 1 rfl rfl k

theorem cell_9037_19683 (k : ℕ) : Options (9037+19683*k) := @directAt 9037 19683 9037 19683 coupon503 0 1 rfl rfl k

theorem cell_15598_19683 (k : ℕ) : Options (15598+19683*k) := @directAt 15598 19683 15598 19683 coupon504 0 1 rfl rfl k

theorem cell_2476_6561 : ∀ k, Options (2476+6561*k) :=
  split (r:=2476) (m:=6561) cell_2476_19683 cell_9037_19683 cell_15598_19683

theorem cell_4663_19683 (k : ℕ) : Options (4663+19683*k) := @signedAt 4663 19683 289 729 4663 19683 coupon500 coupon505 6 27 0 1 rfl rfl rfl rfl k

theorem cell_11224_59049 (k : ℕ) : Options (11224+59049*k) := @directAt 11224 59049 11224 59049 coupon506 0 1 rfl rfl k

theorem cell_30907_59049 (k : ℕ) : Options (30907+59049*k) := @directAt 30907 59049 30907 59049 coupon507 0 1 rfl rfl k

theorem cell_50590_59049 (k : ℕ) : Options (50590+59049*k) := @directAt 50590 59049 50590 59049 coupon508 0 1 rfl rfl k

theorem cell_11224_19683 : ∀ k, Options (11224+19683*k) :=
  split (r:=11224) (m:=19683) cell_11224_59049 cell_30907_59049 cell_50590_59049

theorem cell_17785_19683 (k : ℕ) : Options (17785+19683*k) := @directAt 17785 19683 17785 19683 coupon509 0 1 rfl rfl k

theorem cell_4663_6561 : ∀ k, Options (4663+6561*k) :=
  split (r:=4663) (m:=6561) cell_4663_19683 cell_11224_19683 cell_17785_19683

theorem cell_289_2187 : ∀ k, Options (289+2187*k) :=
  split (r:=289) (m:=2187) cell_289_6561 cell_2476_6561 cell_4663_6561

theorem cell_1018_2187 (k : ℕ) : Options (1018+2187*k) := @signedAt 1018 2187 289 729 1018 2187 coupon500 coupon510 1 3 0 1 rfl rfl rfl rfl k

theorem cell_1747_2187 (k : ℕ) : Options (1747+2187*k) := @directAt 1747 2187 1747 2187 coupon511 0 1 rfl rfl k

theorem cell_289_729 : ∀ k, Options (289+729*k) :=
  split (r:=289) (m:=729) cell_289_2187 cell_1018_2187 cell_1747_2187

theorem cell_532_729 (k : ℕ) : Options (532+729*k) := @directAt 532 729 532 729 coupon512 0 1 rfl rfl k

theorem cell_46_243 : ∀ k, Options (46+243*k) :=
  split (r:=46) (m:=243) cell_46_729 cell_289_729 cell_532_729

theorem cell_127_2187 (k : ℕ) : Options (127+2187*k) := @directAt 127 2187 127 2187 coupon513 0 1 rfl rfl k

theorem cell_856_2187 (k : ℕ) : Options (856+2187*k) := @directAt 856 2187 856 2187 coupon514 0 1 rfl rfl k

theorem cell_1585_6561 (k : ℕ) : Options (1585+6561*k) := @directAt 1585 6561 1585 6561 coupon516 0 1 rfl rfl k

theorem cell_3772_19683 (k : ℕ) : Options (3772+19683*k) := @signedAt 3772 19683 3772 19683 1585 2187 coupon517 coupon515 0 1 1 9 rfl rfl rfl rfl k

theorem cell_10333_19683 (k : ℕ) : Options (10333+19683*k) := @directAt 10333 19683 10333 19683 coupon518 0 1 rfl rfl k

theorem cell_16894_19683 (k : ℕ) : Options (16894+19683*k) := @directAt 16894 19683 16894 19683 coupon519 0 1 rfl rfl k

theorem cell_3772_6561 : ∀ k, Options (3772+6561*k) :=
  split (r:=3772) (m:=6561) cell_3772_19683 cell_10333_19683 cell_16894_19683

theorem cell_5959_6561 (k : ℕ) : Options (5959+6561*k) := @directAt 5959 6561 5959 6561 coupon520 0 1 rfl rfl k

theorem cell_1585_2187 : ∀ k, Options (1585+2187*k) :=
  split (r:=1585) (m:=2187) cell_1585_6561 cell_3772_6561 cell_5959_6561

theorem cell_127_729 : ∀ k, Options (127+729*k) :=
  split (r:=127) (m:=729) cell_127_2187 cell_856_2187 cell_1585_2187

theorem cell_370_2187 (k : ℕ) : Options (370+2187*k) := @signedAt 370 2187 370 729 370 2187 coupon521 coupon522 0 3 0 1 rfl rfl rfl rfl k

theorem cell_1099_2187 (k : ℕ) : Options (1099+2187*k) := @directAt 1099 2187 1099 2187 coupon523 0 1 rfl rfl k

theorem cell_1828_2187 (k : ℕ) : Options (1828+2187*k) := @directAt 1828 2187 1828 2187 coupon524 0 1 rfl rfl k

theorem cell_370_729 : ∀ k, Options (370+729*k) :=
  split (r:=370) (m:=729) cell_370_2187 cell_1099_2187 cell_1828_2187

theorem cell_613_2187 (k : ℕ) : Options (613+2187*k) := @directAt 613 2187 613 2187 coupon526 0 1 rfl rfl k

theorem cell_1342_2187 (k : ℕ) : Options (1342+2187*k) := @directAt 1342 2187 1342 2187 coupon527 0 1 rfl rfl k

theorem cell_2071_19683 (k : ℕ) : Options (2071+19683*k) := @signedAt 2071 19683 2071 19683 613 729 coupon528 coupon525 0 1 2 27 rfl rfl rfl rfl k

theorem cell_8632_19683 (k : ℕ) : Options (8632+19683*k) := @signedAt 8632 19683 8632 19683 613 729 coupon529 coupon525 0 1 11 27 rfl rfl rfl rfl k

theorem cell_15193_19683 (k : ℕ) : Options (15193+19683*k) := @signedAt 15193 19683 15193 19683 613 729 coupon530 coupon525 0 1 20 27 rfl rfl rfl rfl k

theorem cell_2071_6561 : ∀ k, Options (2071+6561*k) :=
  split (r:=2071) (m:=6561) cell_2071_19683 cell_8632_19683 cell_15193_19683

theorem cell_4258_19683 (k : ℕ) : Options (4258+19683*k) := @directAt 4258 19683 4258 19683 coupon531 0 1 rfl rfl k

theorem cell_10819_19683 (k : ℕ) : Options (10819+19683*k) := @directAt 10819 19683 10819 19683 coupon532 0 1 rfl rfl k

theorem cell_17380_19683 (k : ℕ) : Options (17380+19683*k) := @directAt 17380 19683 17380 19683 coupon533 0 1 rfl rfl k

theorem cell_4258_6561 : ∀ k, Options (4258+6561*k) :=
  split (r:=4258) (m:=6561) cell_4258_19683 cell_10819_19683 cell_17380_19683

theorem cell_6445_6561 (k : ℕ) : Options (6445+6561*k) := @directAt 6445 6561 6445 6561 coupon534 0 1 rfl rfl k

theorem cell_2071_2187 : ∀ k, Options (2071+2187*k) :=
  split (r:=2071) (m:=2187) cell_2071_6561 cell_4258_6561 cell_6445_6561

theorem cell_613_729 : ∀ k, Options (613+729*k) :=
  split (r:=613) (m:=729) cell_613_2187 cell_1342_2187 cell_2071_2187

theorem cell_127_243 : ∀ k, Options (127+243*k) :=
  split (r:=127) (m:=243) cell_127_729 cell_370_729 cell_613_729

theorem cell_208_243 (k : ℕ) : Options (208+243*k) := @directAt 208 243 208 243 coupon535 0 1 rfl rfl k

theorem cell_46_81 : ∀ k, Options (46+81*k) :=
  split (r:=46) (m:=81) cell_46_243 cell_127_243 cell_208_243

theorem cell_73_2187 (k : ℕ) : Options (73+2187*k) := @directAt 73 2187 73 2187 coupon536 0 1 rfl rfl k

theorem cell_802_2187 (k : ℕ) : Options (802+2187*k) := @directAt 802 2187 802 2187 coupon537 0 1 rfl rfl k

theorem cell_1531_2187 (k : ℕ) : Options (1531+2187*k) := @directAt 1531 2187 1531 2187 coupon538 0 1 rfl rfl k

theorem cell_73_729 : ∀ k, Options (73+729*k) :=
  split (r:=73) (m:=729) cell_73_2187 cell_802_2187 cell_1531_2187

theorem cell_316_2187 (k : ℕ) : Options (316+2187*k) := @signedAt 316 2187 316 2187 316 729 coupon540 coupon539 0 1 0 3 rfl rfl rfl rfl k

theorem cell_1045_19683 (k : ℕ) : Options (1045+19683*k) := @directAt 1045 19683 1045 19683 coupon541 0 1 rfl rfl k

theorem cell_7606_19683 (k : ℕ) : Options (7606+19683*k) := @signedAt 7606 19683 7606 19683 316 729 coupon542 coupon539 0 1 10 27 rfl rfl rfl rfl k

theorem cell_14167_19683 (k : ℕ) : Options (14167+19683*k) := @directAt 14167 19683 14167 19683 coupon543 0 1 rfl rfl k

theorem cell_1045_6561 : ∀ k, Options (1045+6561*k) :=
  split (r:=1045) (m:=6561) cell_1045_19683 cell_7606_19683 cell_14167_19683

theorem cell_3232_19683 (k : ℕ) : Options (3232+19683*k) := @directAt 3232 19683 3232 19683 coupon544 0 1 rfl rfl k

theorem cell_9793_19683 (k : ℕ) : Options (9793+19683*k) := @directAt 9793 19683 9793 19683 coupon545 0 1 rfl rfl k

theorem cell_16354_19683 (k : ℕ) : Options (16354+19683*k) := @directAt 16354 19683 16354 19683 coupon546 0 1 rfl rfl k

theorem cell_3232_6561 : ∀ k, Options (3232+6561*k) :=
  split (r:=3232) (m:=6561) cell_3232_19683 cell_9793_19683 cell_16354_19683

theorem cell_5419_19683 (k : ℕ) : Options (5419+19683*k) := @signedAt 5419 19683 5419 19683 316 729 coupon547 coupon539 0 1 7 27 rfl rfl rfl rfl k

theorem cell_11980_19683 (k : ℕ) : Options (11980+19683*k) := @signedAt 11980 19683 11980 19683 316 729 coupon548 coupon539 0 1 16 27 rfl rfl rfl rfl k

theorem cell_18541_59049 (k : ℕ) : Options (18541+59049*k) := @directAt 18541 59049 18541 59049 coupon549 0 1 rfl rfl k

theorem cell_38224_59049 (k : ℕ) : Options (38224+59049*k) := @signedAt 38224 59049 38224 59049 316 729 coupon550 coupon539 0 1 52 81 rfl rfl rfl rfl k

theorem cell_57907_59049 (k : ℕ) : Options (57907+59049*k) := @signedAt 57907 59049 57907 59049 316 729 coupon551 coupon539 0 1 79 81 rfl rfl rfl rfl k

theorem cell_18541_19683 : ∀ k, Options (18541+19683*k) :=
  split (r:=18541) (m:=19683) cell_18541_59049 cell_38224_59049 cell_57907_59049

theorem cell_5419_6561 : ∀ k, Options (5419+6561*k) :=
  split (r:=5419) (m:=6561) cell_5419_19683 cell_11980_19683 cell_18541_19683

theorem cell_1045_2187 : ∀ k, Options (1045+2187*k) :=
  split (r:=1045) (m:=2187) cell_1045_6561 cell_3232_6561 cell_5419_6561

theorem cell_1774_2187 (k : ℕ) : Options (1774+2187*k) := @directAt 1774 2187 1774 2187 coupon552 0 1 rfl rfl k

theorem cell_316_729 : ∀ k, Options (316+729*k) :=
  split (r:=316) (m:=729) cell_316_2187 cell_1045_2187 cell_1774_2187

theorem cell_559_6561 (k : ℕ) : Options (559+6561*k) := @signedAt 559 6561 559 6561 559 2187 coupon554 coupon553 0 1 0 3 rfl rfl rfl rfl k

theorem cell_2746_6561 (k : ℕ) : Options (2746+6561*k) := @directAt 2746 6561 2746 6561 coupon555 0 1 rfl rfl k

theorem cell_4933_6561 (k : ℕ) : Options (4933+6561*k) := @signedAt 4933 6561 4933 6561 559 2187 coupon556 coupon553 0 1 2 3 rfl rfl rfl rfl k

theorem cell_559_2187 : ∀ k, Options (559+2187*k) :=
  split (r:=559) (m:=2187) cell_559_6561 cell_2746_6561 cell_4933_6561

theorem cell_1288_2187 (k : ℕ) : Options (1288+2187*k) := @signedAt 1288 2187 1288 2187 1288 2187 coupon557 coupon558 0 1 0 1 rfl rfl rfl rfl k

theorem cell_2017_2187 (k : ℕ) : Options (2017+2187*k) := @directAt 2017 2187 2017 2187 coupon559 0 1 rfl rfl k

theorem cell_559_729 : ∀ k, Options (559+729*k) :=
  split (r:=559) (m:=729) cell_559_2187 cell_1288_2187 cell_2017_2187

theorem cell_73_243 : ∀ k, Options (73+243*k) :=
  split (r:=73) (m:=243) cell_73_729 cell_316_729 cell_559_729

theorem cell_154_729 (k : ℕ) : Options (154+729*k) := @signedAt 154 729 154 729 154 729 coupon560 coupon561 0 1 0 1 rfl rfl rfl rfl k

theorem cell_397_2187 (k : ℕ) : Options (397+2187*k) := @directAt 397 2187 397 2187 coupon563 0 1 rfl rfl k

theorem cell_1126_2187 (k : ℕ) : Options (1126+2187*k) := @signedAt 1126 2187 1126 2187 397 729 coupon564 coupon562 0 1 1 3 rfl rfl rfl rfl k

theorem cell_1855_2187 (k : ℕ) : Options (1855+2187*k) := @directAt 1855 2187 1855 2187 coupon565 0 1 rfl rfl k

theorem cell_397_729 : ∀ k, Options (397+729*k) :=
  split (r:=397) (m:=729) cell_397_2187 cell_1126_2187 cell_1855_2187

theorem cell_640_2187 (k : ℕ) : Options (640+2187*k) := @signedAt 640 2187 640 2187 640 729 coupon567 coupon566 0 1 0 3 rfl rfl rfl rfl k

theorem cell_1369_19683 (k : ℕ) : Options (1369+19683*k) := @directAt 1369 19683 1369 19683 coupon568 0 1 rfl rfl k

theorem cell_7930_19683 (k : ℕ) : Options (7930+19683*k) := @directAt 7930 19683 7930 19683 coupon569 0 1 rfl rfl k

theorem cell_14491_19683 (k : ℕ) : Options (14491+19683*k) := @directAt 14491 19683 14491 19683 coupon570 0 1 rfl rfl k

theorem cell_1369_6561 : ∀ k, Options (1369+6561*k) :=
  split (r:=1369) (m:=6561) cell_1369_19683 cell_7930_19683 cell_14491_19683

theorem cell_3556_6561 (k : ℕ) : Options (3556+6561*k) := @signedAt 3556 6561 3556 6561 640 729 coupon571 coupon566 0 1 4 9 rfl rfl rfl rfl k

theorem cell_5743_6561 (k : ℕ) : Options (5743+6561*k) := @directAt 5743 6561 5743 6561 coupon572 0 1 rfl rfl k

theorem cell_1369_2187 : ∀ k, Options (1369+2187*k) :=
  split (r:=1369) (m:=2187) cell_1369_6561 cell_3556_6561 cell_5743_6561

theorem cell_2098_2187 (k : ℕ) : Options (2098+2187*k) := @directAt 2098 2187 2098 2187 coupon573 0 1 rfl rfl k

theorem cell_640_729 : ∀ k, Options (640+729*k) :=
  split (r:=640) (m:=729) cell_640_2187 cell_1369_2187 cell_2098_2187

theorem cell_154_243 : ∀ k, Options (154+243*k) :=
  split (r:=154) (m:=243) cell_154_729 cell_397_729 cell_640_729

theorem cell_235_243 (k : ℕ) : Options (235+243*k) := @directAt 235 243 235 243 coupon574 0 1 rfl rfl k

theorem cell_73_81 : ∀ k, Options (73+81*k) :=
  split (r:=73) (m:=81) cell_73_243 cell_154_243 cell_235_243

theorem cell_19_27 : ∀ k, Options (19+27*k) :=
  split (r:=19) (m:=27) cell_19_81 cell_46_81 cell_73_81

end CollatzConjecture.Row314Exact62Coupons
