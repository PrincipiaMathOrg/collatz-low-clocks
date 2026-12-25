import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants16
import Collatz.Community.Ledger.Row314Exact62Grants17
import Collatz.Community.Ledger.Row314Exact62Grants18
import Collatz.Community.Ledger.Row314Exact62Grants19
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_13_2187 (k : ℕ) : Options (13+2187*k) := @signedAt 13 2187 13 2187 13 2187 coupon662 coupon663 0 1 0 1 rfl rfl rfl rfl k

theorem cell_742_2187 (k : ℕ) : Options (742+2187*k) := @signedAt 742 2187 742 2187 742 2187 coupon664 coupon665 0 1 0 1 rfl rfl rfl rfl k

theorem cell_1471_2187 (k : ℕ) : Options (1471+2187*k) := @directAt 1471 2187 1471 2187 coupon666 0 1 rfl rfl k

theorem cell_13_729 : ∀ k, Options (13+729*k) :=
  split (r:=13) (m:=729) cell_13_2187 cell_742_2187 cell_1471_2187

theorem cell_256_2187 (k : ℕ) : Options (256+2187*k) := @directAt 256 2187 256 2187 coupon667 0 1 rfl rfl k

theorem cell_985_2187 (k : ℕ) : Options (985+2187*k) := @directAt 985 2187 985 2187 coupon668 0 1 rfl rfl k

theorem cell_1714_6561 (k : ℕ) : Options (1714+6561*k) := @directAt 1714 6561 1714 6561 coupon670 0 1 rfl rfl k

theorem cell_3901_6561 (k : ℕ) : Options (3901+6561*k) := @signedAt 3901 6561 3901 6561 1714 2187 coupon671 coupon669 0 1 1 3 rfl rfl rfl rfl k

theorem cell_6088_6561 (k : ℕ) : Options (6088+6561*k) := @directAt 6088 6561 6088 6561 coupon672 0 1 rfl rfl k

theorem cell_1714_2187 : ∀ k, Options (1714+2187*k) :=
  split (r:=1714) (m:=2187) cell_1714_6561 cell_3901_6561 cell_6088_6561

theorem cell_256_729 : ∀ k, Options (256+729*k) :=
  split (r:=256) (m:=729) cell_256_2187 cell_985_2187 cell_1714_2187

theorem cell_499_2187 (k : ℕ) : Options (499+2187*k) := @directAt 499 2187 499 2187 coupon673 0 1 rfl rfl k

theorem cell_1228_2187 (k : ℕ) : Options (1228+2187*k) := @directAt 1228 2187 1228 2187 coupon674 0 1 rfl rfl k

theorem cell_1957_6561 (k : ℕ) : Options (1957+6561*k) := @directAt 1957 6561 1957 6561 coupon675 0 1 rfl rfl k

theorem cell_4144_6561 (k : ℕ) : Options (4144+6561*k) := @directAt 4144 6561 4144 6561 coupon676 0 1 rfl rfl k

theorem cell_6331_6561 (k : ℕ) : Options (6331+6561*k) := @directAt 6331 6561 6331 6561 coupon677 0 1 rfl rfl k

theorem cell_1957_2187 : ∀ k, Options (1957+2187*k) :=
  split (r:=1957) (m:=2187) cell_1957_6561 cell_4144_6561 cell_6331_6561

theorem cell_499_729 : ∀ k, Options (499+729*k) :=
  split (r:=499) (m:=729) cell_499_2187 cell_1228_2187 cell_1957_2187

theorem cell_13_243 : ∀ k, Options (13+243*k) :=
  split (r:=13) (m:=243) cell_13_729 cell_256_729 cell_499_729

theorem cell_94_243 (k : ℕ) : Options (94+243*k) := @directAt 94 243 94 243 coupon678 0 1 rfl rfl k

theorem cell_175_2187 (k : ℕ) : Options (175+2187*k) := @directAt 175 2187 175 2187 coupon679 0 1 rfl rfl k

theorem cell_904_2187 (k : ℕ) : Options (904+2187*k) := @directAt 904 2187 904 2187 coupon680 0 1 rfl rfl k

theorem cell_1633_2187 (k : ℕ) : Options (1633+2187*k) := @directAt 1633 2187 1633 2187 coupon681 0 1 rfl rfl k

theorem cell_175_729 : ∀ k, Options (175+729*k) :=
  split (r:=175) (m:=729) cell_175_2187 cell_904_2187 cell_1633_2187

theorem cell_418_729 (k : ℕ) : Options (418+729*k) := @directAt 418 729 418 729 coupon682 0 1 rfl rfl k

theorem cell_661_729 (k : ℕ) : Options (661+729*k) := @directAt 661 729 661 729 coupon683 0 1 rfl rfl k

theorem cell_175_243 : ∀ k, Options (175+243*k) :=
  split (r:=175) (m:=243) cell_175_729 cell_418_729 cell_661_729

theorem cell_13_81 : ∀ k, Options (13+81*k) :=
  split (r:=13) (m:=81) cell_13_243 cell_94_243 cell_175_243

theorem cell_40_729 (k : ℕ) : Options (40+729*k) := @directAt 40 729 40 729 coupon685 0 1 rfl rfl k

theorem cell_283_729 (k : ℕ) : Options (283+729*k) := @directAt 283 729 283 729 coupon686 0 1 rfl rfl k

theorem cell_526_729 (k : ℕ) : Options (526+729*k) := @signedAt 526 729 526 729 40 81 coupon687 coupon684 0 1 6 9 rfl rfl rfl rfl k

theorem cell_40_243 : ∀ k, Options (40+243*k) :=
  split (r:=40) (m:=243) cell_40_729 cell_283_729 cell_526_729

theorem cell_121_729 (k : ℕ) : Options (121+729*k) := @directAt 121 729 121 729 coupon688 0 1 rfl rfl k

theorem cell_364_729 (k : ℕ) : Options (364+729*k) := @directAt 364 729 364 729 coupon689 0 1 rfl rfl k

theorem cell_607_729 (k : ℕ) : Options (607+729*k) := @directAt 607 729 607 729 coupon690 0 1 rfl rfl k

theorem cell_121_243 : ∀ k, Options (121+243*k) :=
  split (r:=121) (m:=243) cell_121_729 cell_364_729 cell_607_729

theorem cell_202_729 (k : ℕ) : Options (202+729*k) := @directAt 202 729 202 729 coupon691 0 1 rfl rfl k

theorem cell_445_2187 (k : ℕ) : Options (445+2187*k) := @directAt 445 2187 445 2187 coupon692 0 1 rfl rfl k

theorem cell_1174_2187 (k : ℕ) : Options (1174+2187*k) := @directAt 1174 2187 1174 2187 coupon693 0 1 rfl rfl k

theorem cell_1903_2187 (k : ℕ) : Options (1903+2187*k) := @directAt 1903 2187 1903 2187 coupon694 0 1 rfl rfl k

theorem cell_445_729 : ∀ k, Options (445+729*k) :=
  split (r:=445) (m:=729) cell_445_2187 cell_1174_2187 cell_1903_2187

theorem cell_688_729 (k : ℕ) : Options (688+729*k) := @directAt 688 729 688 729 coupon695 0 1 rfl rfl k

theorem cell_202_243 : ∀ k, Options (202+243*k) :=
  split (r:=202) (m:=243) cell_202_729 cell_445_729 cell_688_729

theorem cell_40_81 : ∀ k, Options (40+81*k) :=
  split (r:=40) (m:=81) cell_40_243 cell_121_243 cell_202_243

theorem cell_67_6561 (k : ℕ) : Options (67+6561*k) := @directAt 67 6561 67 6561 coupon696 0 1 rfl rfl k

theorem cell_2254_6561 (k : ℕ) : Options (2254+6561*k) := @directAt 2254 6561 2254 6561 coupon697 0 1 rfl rfl k

theorem cell_4441_19683 (k : ℕ) : Options (4441+19683*k) := @directAt 4441 19683 4441 19683 coupon698 0 1 rfl rfl k

theorem cell_11002_19683 (k : ℕ) : Options (11002+19683*k) := @directAt 11002 19683 11002 19683 coupon699 0 1 rfl rfl k

theorem cell_17563_19683 (k : ℕ) : Options (17563+19683*k) := @directAt 17563 19683 17563 19683 coupon700 0 1 rfl rfl k

theorem cell_4441_6561 : ∀ k, Options (4441+6561*k) :=
  split (r:=4441) (m:=6561) cell_4441_19683 cell_11002_19683 cell_17563_19683

theorem cell_67_2187 : ∀ k, Options (67+2187*k) :=
  split (r:=67) (m:=2187) cell_67_6561 cell_2254_6561 cell_4441_6561

theorem cell_796_2187 (k : ℕ) : Options (796+2187*k) := @directAt 796 2187 796 2187 coupon701 0 1 rfl rfl k

theorem cell_1525_2187 (k : ℕ) : Options (1525+2187*k) := @directAt 1525 2187 1525 2187 coupon702 0 1 rfl rfl k

theorem cell_67_729 : ∀ k, Options (67+729*k) :=
  split (r:=67) (m:=729) cell_67_2187 cell_796_2187 cell_1525_2187

theorem cell_310_19683 (k : ℕ) : Options (310+19683*k) := @directAt 310 19683 310 19683 coupon703 0 1 rfl rfl k

theorem cell_6871_19683 (k : ℕ) : Options (6871+19683*k) := @directAt 6871 19683 6871 19683 coupon704 0 1 rfl rfl k

theorem cell_13432_19683 (k : ℕ) : Options (13432+19683*k) := @directAt 13432 19683 13432 19683 coupon705 0 1 rfl rfl k

theorem cell_310_6561 : ∀ k, Options (310+6561*k) :=
  split (r:=310) (m:=6561) cell_310_19683 cell_6871_19683 cell_13432_19683

theorem cell_2497_6561 (k : ℕ) : Options (2497+6561*k) := @directAt 2497 6561 2497 6561 coupon706 0 1 rfl rfl k

theorem cell_4684_6561 (k : ℕ) : Options (4684+6561*k) := @directAt 4684 6561 4684 6561 coupon707 0 1 rfl rfl k

theorem cell_310_2187 : ∀ k, Options (310+2187*k) :=
  split (r:=310) (m:=2187) cell_310_6561 cell_2497_6561 cell_4684_6561

theorem cell_1039_2187 (k : ℕ) : Options (1039+2187*k) := @directAt 1039 2187 1039 2187 coupon708 0 1 rfl rfl k

theorem cell_1768_2187 (k : ℕ) : Options (1768+2187*k) := @directAt 1768 2187 1768 2187 coupon709 0 1 rfl rfl k

theorem cell_310_729 : ∀ k, Options (310+729*k) :=
  split (r:=310) (m:=729) cell_310_2187 cell_1039_2187 cell_1768_2187

theorem cell_553_19683 (k : ℕ) : Options (553+19683*k) := @directAt 553 19683 553 19683 coupon711 0 1 rfl rfl k

theorem cell_7114_19683 (k : ℕ) : Options (7114+19683*k) := @directAt 7114 19683 7114 19683 coupon712 0 1 rfl rfl k

theorem cell_13675_19683 (k : ℕ) : Options (13675+19683*k) := @directAt 13675 19683 13675 19683 coupon713 0 1 rfl rfl k

theorem cell_553_6561 : ∀ k, Options (553+6561*k) :=
  split (r:=553) (m:=6561) cell_553_19683 cell_7114_19683 cell_13675_19683

theorem cell_2740_19683 (k : ℕ) : Options (2740+19683*k) := @signedAt 2740 19683 2740 19683 553 729 coupon714 coupon710 0 1 3 27 rfl rfl rfl rfl k

theorem cell_9301_19683 (k : ℕ) : Options (9301+19683*k) := @directAt 9301 19683 9301 19683 coupon715 0 1 rfl rfl k

theorem cell_15862_59049 (k : ℕ) : Options (15862+59049*k) := @directAt 15862 59049 15862 59049 coupon716 0 1 rfl rfl k

theorem cell_35545_59049 (k : ℕ) : Options (35545+59049*k) := @directAt 35545 59049 35545 59049 coupon717 0 1 rfl rfl k

theorem cell_55228_59049 (k : ℕ) : Options (55228+59049*k) := @signedAt 55228 59049 55228 59049 553 729 coupon718 coupon710 0 1 75 81 rfl rfl rfl rfl k

theorem cell_15862_19683 : ∀ k, Options (15862+19683*k) :=
  split (r:=15862) (m:=19683) cell_15862_59049 cell_35545_59049 cell_55228_59049

theorem cell_2740_6561 : ∀ k, Options (2740+6561*k) :=
  split (r:=2740) (m:=6561) cell_2740_19683 cell_9301_19683 cell_15862_19683

theorem cell_4927_19683 (k : ℕ) : Options (4927+19683*k) := @signedAt 4927 19683 4927 19683 553 729 coupon719 coupon710 0 1 6 27 rfl rfl rfl rfl k

theorem cell_11488_19683 (k : ℕ) : Options (11488+19683*k) := @directAt 11488 19683 11488 19683 coupon720 0 1 rfl rfl k

theorem cell_18049_19683 (k : ℕ) : Options (18049+19683*k) := @signedAt 18049 19683 18049 19683 553 729 coupon721 coupon710 0 1 24 27 rfl rfl rfl rfl k

theorem cell_4927_6561 : ∀ k, Options (4927+6561*k) :=
  split (r:=4927) (m:=6561) cell_4927_19683 cell_11488_19683 cell_18049_19683

theorem cell_553_2187 : ∀ k, Options (553+2187*k) :=
  split (r:=553) (m:=2187) cell_553_6561 cell_2740_6561 cell_4927_6561

theorem cell_1282_2187 (k : ℕ) : Options (1282+2187*k) := @directAt 1282 2187 1282 2187 coupon722 0 1 rfl rfl k

theorem cell_2011_2187 (k : ℕ) : Options (2011+2187*k) := @signedAt 2011 2187 2011 2187 553 729 coupon723 coupon710 0 1 2 3 rfl rfl rfl rfl k

theorem cell_553_729 : ∀ k, Options (553+729*k) :=
  split (r:=553) (m:=729) cell_553_2187 cell_1282_2187 cell_2011_2187

theorem cell_67_243 : ∀ k, Options (67+243*k) :=
  split (r:=67) (m:=243) cell_67_729 cell_310_729 cell_553_729

theorem cell_148_2187 (k : ℕ) : Options (148+2187*k) := @signedAt 148 2187 148 2187 148 243 coupon725 coupon724 0 1 0 9 rfl rfl rfl rfl k

theorem cell_877_6561 (k : ℕ) : Options (877+6561*k) := @directAt 877 6561 877 6561 coupon726 0 1 rfl rfl k

theorem cell_3064_6561 (k : ℕ) : Options (3064+6561*k) := @directAt 3064 6561 3064 6561 coupon727 0 1 rfl rfl k

theorem cell_5251_6561 (k : ℕ) : Options (5251+6561*k) := @directAt 5251 6561 5251 6561 coupon728 0 1 rfl rfl k

theorem cell_877_2187 : ∀ k, Options (877+2187*k) :=
  split (r:=877) (m:=2187) cell_877_6561 cell_3064_6561 cell_5251_6561

theorem cell_1606_6561 (k : ℕ) : Options (1606+6561*k) := @directAt 1606 6561 1606 6561 coupon729 0 1 rfl rfl k

theorem cell_3793_6561 (k : ℕ) : Options (3793+6561*k) := @directAt 3793 6561 3793 6561 coupon730 0 1 rfl rfl k

theorem cell_5980_19683 (k : ℕ) : Options (5980+19683*k) := @directAt 5980 19683 5980 19683 coupon731 0 1 rfl rfl k

theorem cell_12541_19683 (k : ℕ) : Options (12541+19683*k) := @signedAt 12541 19683 12541 19683 148 243 coupon732 coupon724 0 1 51 81 rfl rfl rfl rfl k

theorem cell_19102_19683 (k : ℕ) : Options (19102+19683*k) := @directAt 19102 19683 19102 19683 coupon733 0 1 rfl rfl k

theorem cell_5980_6561 : ∀ k, Options (5980+6561*k) :=
  split (r:=5980) (m:=6561) cell_5980_19683 cell_12541_19683 cell_19102_19683

theorem cell_1606_2187 : ∀ k, Options (1606+2187*k) :=
  split (r:=1606) (m:=2187) cell_1606_6561 cell_3793_6561 cell_5980_6561

theorem cell_148_729 : ∀ k, Options (148+729*k) :=
  split (r:=148) (m:=729) cell_148_2187 cell_877_2187 cell_1606_2187

theorem cell_391_6561 (k : ℕ) : Options (391+6561*k) := @directAt 391 6561 391 6561 coupon734 0 1 rfl rfl k

theorem cell_2578_19683 (k : ℕ) : Options (2578+19683*k) := @directAt 2578 19683 2578 19683 coupon735 0 1 rfl rfl k

theorem cell_9139_19683 (k : ℕ) : Options (9139+19683*k) := @signedAt 9139 19683 9139 19683 148 243 coupon736 coupon724 0 1 37 81 rfl rfl rfl rfl k

theorem cell_15700_59049 (k : ℕ) : Options (15700+59049*k) := @signedAt 15700 59049 15700 59049 148 243 coupon737 coupon724 0 1 64 243 rfl rfl rfl rfl k

theorem cell_35383_59049 (k : ℕ) : Options (35383+59049*k) := @signedAt 35383 59049 35383 59049 148 243 coupon738 coupon724 0 1 145 243 rfl rfl rfl rfl k

theorem cell_55066_59049 (k : ℕ) : Options (55066+59049*k) := @directAt 55066 59049 55066 59049 coupon739 0 1 rfl rfl k

theorem cell_15700_19683 : ∀ k, Options (15700+19683*k) :=
  split (r:=15700) (m:=19683) cell_15700_59049 cell_35383_59049 cell_55066_59049

theorem cell_2578_6561 : ∀ k, Options (2578+6561*k) :=
  split (r:=2578) (m:=6561) cell_2578_19683 cell_9139_19683 cell_15700_19683

theorem cell_4765_19683 (k : ℕ) : Options (4765+19683*k) := @signedAt 4765 19683 4765 19683 148 243 coupon740 coupon724 0 1 19 81 rfl rfl rfl rfl k

theorem cell_11326_19683 (k : ℕ) : Options (11326+19683*k) := @signedAt 11326 19683 11326 19683 148 243 coupon741 coupon724 0 1 46 81 rfl rfl rfl rfl k

theorem cell_17887_19683 (k : ℕ) : Options (17887+19683*k) := @directAt 17887 19683 17887 19683 coupon742 0 1 rfl rfl k

theorem cell_4765_6561 : ∀ k, Options (4765+6561*k) :=
  split (r:=4765) (m:=6561) cell_4765_19683 cell_11326_19683 cell_17887_19683

theorem cell_391_2187 : ∀ k, Options (391+2187*k) :=
  split (r:=391) (m:=2187) cell_391_6561 cell_2578_6561 cell_4765_6561

theorem cell_1120_19683 (k : ℕ) : Options (1120+19683*k) := @signedAt 1120 19683 1120 19683 148 243 coupon743 coupon724 0 1 4 81 rfl rfl rfl rfl k

theorem cell_7681_19683 (k : ℕ) : Options (7681+19683*k) := @signedAt 7681 19683 7681 19683 148 243 coupon744 coupon724 0 1 31 81 rfl rfl rfl rfl k

theorem cell_14242_19683 (k : ℕ) : Options (14242+19683*k) := @signedAt 14242 19683 14242 19683 148 243 coupon745 coupon724 0 1 58 81 rfl rfl rfl rfl k

theorem cell_1120_6561 : ∀ k, Options (1120+6561*k) :=
  split (r:=1120) (m:=6561) cell_1120_19683 cell_7681_19683 cell_14242_19683

theorem cell_3307_19683 (k : ℕ) : Options (3307+19683*k) := @directAt 3307 19683 3307 19683 coupon746 0 1 rfl rfl k

theorem cell_9868_19683 (k : ℕ) : Options (9868+19683*k) := @directAt 9868 19683 9868 19683 coupon747 0 1 rfl rfl k

theorem cell_16429_59049 (k : ℕ) : Options (16429+59049*k) := @directAt 16429 59049 16429 59049 coupon748 0 1 rfl rfl k

theorem cell_36112_59049 (k : ℕ) : Options (36112+59049*k) := @directAt 36112 59049 36112 59049 coupon749 0 1 rfl rfl k

theorem cell_55795_59049 (k : ℕ) : Options (55795+59049*k) := @directAt 55795 59049 55795 59049 coupon750 0 1 rfl rfl k

theorem cell_16429_19683 : ∀ k, Options (16429+19683*k) :=
  split (r:=16429) (m:=19683) cell_16429_59049 cell_36112_59049 cell_55795_59049

theorem cell_3307_6561 : ∀ k, Options (3307+6561*k) :=
  split (r:=3307) (m:=6561) cell_3307_19683 cell_9868_19683 cell_16429_19683

theorem cell_5494_6561 (k : ℕ) : Options (5494+6561*k) := @signedAt 5494 6561 5494 6561 148 243 coupon751 coupon724 0 1 22 27 rfl rfl rfl rfl k

theorem cell_1120_2187 : ∀ k, Options (1120+2187*k) :=
  split (r:=1120) (m:=2187) cell_1120_6561 cell_3307_6561 cell_5494_6561

theorem cell_1849_2187 (k : ℕ) : Options (1849+2187*k) := @directAt 1849 2187 1849 2187 coupon752 0 1 rfl rfl k

theorem cell_391_729 : ∀ k, Options (391+729*k) :=
  split (r:=391) (m:=729) cell_391_2187 cell_1120_2187 cell_1849_2187

theorem cell_634_6561 (k : ℕ) : Options (634+6561*k) := @directAt 634 6561 634 6561 coupon753 0 1 rfl rfl k

theorem cell_2821_6561 (k : ℕ) : Options (2821+6561*k) := @directAt 2821 6561 2821 6561 coupon754 0 1 rfl rfl k

theorem cell_5008_6561 (k : ℕ) : Options (5008+6561*k) := @signedAt 5008 6561 5008 6561 148 243 coupon755 coupon724 0 1 20 27 rfl rfl rfl rfl k

theorem cell_634_2187 : ∀ k, Options (634+2187*k) :=
  split (r:=634) (m:=2187) cell_634_6561 cell_2821_6561 cell_5008_6561

theorem cell_1363_19683 (k : ℕ) : Options (1363+19683*k) := @signedAt 1363 19683 1363 19683 148 243 coupon756 coupon724 0 1 5 81 rfl rfl rfl rfl k

theorem cell_7924_19683 (k : ℕ) : Options (7924+19683*k) := @directAt 7924 19683 7924 19683 coupon757 0 1 rfl rfl k

theorem cell_14485_19683 (k : ℕ) : Options (14485+19683*k) := @signedAt 14485 19683 14485 19683 148 243 coupon758 coupon724 0 1 59 81 rfl rfl rfl rfl k

theorem cell_1363_6561 : ∀ k, Options (1363+6561*k) :=
  split (r:=1363) (m:=6561) cell_1363_19683 cell_7924_19683 cell_14485_19683

theorem cell_3550_6561 (k : ℕ) : Options (3550+6561*k) := @directAt 3550 6561 3550 6561 coupon759 0 1 rfl rfl k

theorem cell_5737_6561 (k : ℕ) : Options (5737+6561*k) := @directAt 5737 6561 5737 6561 coupon760 0 1 rfl rfl k

theorem cell_1363_2187 : ∀ k, Options (1363+2187*k) :=
  split (r:=1363) (m:=2187) cell_1363_6561 cell_3550_6561 cell_5737_6561

theorem cell_2092_6561 (k : ℕ) : Options (2092+6561*k) := @directAt 2092 6561 2092 6561 coupon761 0 1 rfl rfl k

theorem cell_4279_59049 (k : ℕ) : Options (4279+59049*k) := @directAt 4279 59049 4279 59049 coupon762 0 1 rfl rfl k

theorem cell_23962_59049 (k : ℕ) : Options (23962+59049*k) := @signedAt 23962 59049 23962 59049 148 243 coupon763 coupon724 0 1 98 243 rfl rfl rfl rfl k

theorem cell_43645_59049 (k : ℕ) : Options (43645+59049*k) := @directAt 43645 59049 43645 59049 coupon764 0 1 rfl rfl k

theorem cell_4279_19683 : ∀ k, Options (4279+19683*k) :=
  split (r:=4279) (m:=19683) cell_4279_59049 cell_23962_59049 cell_43645_59049

theorem cell_10840_19683 (k : ℕ) : Options (10840+19683*k) := @directAt 10840 19683 10840 19683 coupon765 0 1 rfl rfl k

theorem cell_17401_19683 (k : ℕ) : Options (17401+19683*k) := @directAt 17401 19683 17401 19683 coupon766 0 1 rfl rfl k

theorem cell_4279_6561 : ∀ k, Options (4279+6561*k) :=
  split (r:=4279) (m:=6561) cell_4279_19683 cell_10840_19683 cell_17401_19683

theorem cell_6466_6561 (k : ℕ) : Options (6466+6561*k) := @signedAt 6466 6561 6466 6561 148 243 coupon767 coupon724 0 1 26 27 rfl rfl rfl rfl k

theorem cell_2092_2187 : ∀ k, Options (2092+2187*k) :=
  split (r:=2092) (m:=2187) cell_2092_6561 cell_4279_6561 cell_6466_6561

theorem cell_634_729 : ∀ k, Options (634+729*k) :=
  split (r:=634) (m:=729) cell_634_2187 cell_1363_2187 cell_2092_2187

theorem cell_148_243 : ∀ k, Options (148+243*k) :=
  split (r:=148) (m:=243) cell_148_729 cell_391_729 cell_634_729

theorem cell_229_19683 (k : ℕ) : Options (229+19683*k) := @directAt 229 19683 229 19683 coupon769 0 1 rfl rfl k

theorem cell_6790_19683 (k : ℕ) : Options (6790+19683*k) := @directAt 6790 19683 6790 19683 coupon770 0 1 rfl rfl k

theorem cell_13351_19683 (k : ℕ) : Options (13351+19683*k) := @directAt 13351 19683 13351 19683 coupon771 0 1 rfl rfl k

theorem cell_229_6561 : ∀ k, Options (229+6561*k) :=
  split (r:=229) (m:=6561) cell_229_19683 cell_6790_19683 cell_13351_19683

theorem cell_2416_19683 (k : ℕ) : Options (2416+19683*k) := @directAt 2416 19683 2416 19683 coupon772 0 1 rfl rfl k

theorem cell_8977_19683 (k : ℕ) : Options (8977+19683*k) := @signedAt 8977 19683 8977 19683 229 243 coupon773 coupon768 0 1 36 81 rfl rfl rfl rfl k

theorem cell_15538_19683 (k : ℕ) : Options (15538+19683*k) := @directAt 15538 19683 15538 19683 coupon774 0 1 rfl rfl k

theorem cell_2416_6561 : ∀ k, Options (2416+6561*k) :=
  split (r:=2416) (m:=6561) cell_2416_19683 cell_8977_19683 cell_15538_19683

theorem cell_4603_6561 (k : ℕ) : Options (4603+6561*k) := @directAt 4603 6561 4603 6561 coupon775 0 1 rfl rfl k

theorem cell_229_2187 : ∀ k, Options (229+2187*k) :=
  split (r:=229) (m:=2187) cell_229_6561 cell_2416_6561 cell_4603_6561

theorem cell_958_2187 (k : ℕ) : Options (958+2187*k) := @directAt 958 2187 958 2187 coupon776 0 1 rfl rfl k

theorem cell_1687_2187 (k : ℕ) : Options (1687+2187*k) := @directAt 1687 2187 1687 2187 coupon777 0 1 rfl rfl k

theorem cell_229_729 : ∀ k, Options (229+729*k) :=
  split (r:=229) (m:=729) cell_229_2187 cell_958_2187 cell_1687_2187

theorem cell_472_729 (k : ℕ) : Options (472+729*k) := @directAt 472 729 472 729 coupon778 0 1 rfl rfl k

theorem cell_715_2187 (k : ℕ) : Options (715+2187*k) := @directAt 715 2187 715 2187 coupon779 0 1 rfl rfl k

theorem cell_1444_2187 (k : ℕ) : Options (1444+2187*k) := @directAt 1444 2187 1444 2187 coupon780 0 1 rfl rfl k

theorem cell_2173_6561 (k : ℕ) : Options (2173+6561*k) := @directAt 2173 6561 2173 6561 coupon781 0 1 rfl rfl k

theorem cell_4360_6561 (k : ℕ) : Options (4360+6561*k) := @directAt 4360 6561 4360 6561 coupon782 0 1 rfl rfl k

theorem cell_6547_6561 (k : ℕ) : Options (6547+6561*k) := @directAt 6547 6561 6547 6561 coupon783 0 1 rfl rfl k

theorem cell_2173_2187 : ∀ k, Options (2173+2187*k) :=
  split (r:=2173) (m:=2187) cell_2173_6561 cell_4360_6561 cell_6547_6561

theorem cell_715_729 : ∀ k, Options (715+729*k) :=
  split (r:=715) (m:=729) cell_715_2187 cell_1444_2187 cell_2173_2187

theorem cell_229_243 : ∀ k, Options (229+243*k) :=
  split (r:=229) (m:=243) cell_229_729 cell_472_729 cell_715_729

theorem cell_67_81 : ∀ k, Options (67+81*k) :=
  split (r:=67) (m:=81) cell_67_243 cell_148_243 cell_229_243

theorem cell_13_27 : ∀ k, Options (13+27*k) :=
  split (r:=13) (m:=27) cell_13_81 cell_40_81 cell_67_81

end CollatzConjecture.Row314Exact62Coupons
