import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants19
import Collatz.Community.Ledger.Row314Exact62Grants20
import Collatz.Community.Ledger.Row314Exact62Grants21
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_22_2187 (k : ℕ) : Options (22+2187*k) := @directAt 22 2187 22 2187 coupon785 0 1 rfl rfl k

theorem cell_751_2187 (k : ℕ) : Options (751+2187*k) := @signedAt 751 2187 751 2187 22 729 coupon786 coupon784 0 1 1 3 rfl rfl rfl rfl k

theorem cell_1480_2187 (k : ℕ) : Options (1480+2187*k) := @signedAt 1480 2187 1480 2187 22 729 coupon787 coupon784 0 1 2 3 rfl rfl rfl rfl k

theorem cell_22_729 : ∀ k, Options (22+729*k) :=
  split (r:=22) (m:=729) cell_22_2187 cell_751_2187 cell_1480_2187

theorem cell_265_2187 (k : ℕ) : Options (265+2187*k) := @signedAt 265 2187 265 2187 265 729 coupon789 coupon788 0 1 0 3 rfl rfl rfl rfl k

theorem cell_994_2187 (k : ℕ) : Options (994+2187*k) := @signedAt 994 2187 994 2187 265 729 coupon790 coupon788 0 1 1 3 rfl rfl rfl rfl k

theorem cell_1723_6561 (k : ℕ) : Options (1723+6561*k) := @signedAt 1723 6561 1723 6561 265 729 coupon791 coupon788 0 1 2 9 rfl rfl rfl rfl k

theorem cell_3910_6561 (k : ℕ) : Options (3910+6561*k) := @directAt 3910 6561 3910 6561 coupon792 0 1 rfl rfl k

theorem cell_6097_6561 (k : ℕ) : Options (6097+6561*k) := @directAt 6097 6561 6097 6561 coupon793 0 1 rfl rfl k

theorem cell_1723_2187 : ∀ k, Options (1723+2187*k) :=
  split (r:=1723) (m:=2187) cell_1723_6561 cell_3910_6561 cell_6097_6561

theorem cell_265_729 : ∀ k, Options (265+729*k) :=
  split (r:=265) (m:=729) cell_265_2187 cell_994_2187 cell_1723_2187

theorem cell_508_729 (k : ℕ) : Options (508+729*k) := @signedAt 508 729 508 729 508 729 coupon794 coupon795 0 1 0 1 rfl rfl rfl rfl k

theorem cell_22_243 : ∀ k, Options (22+243*k) :=
  split (r:=22) (m:=243) cell_22_729 cell_265_729 cell_508_729

theorem cell_103_729 (k : ℕ) : Options (103+729*k) := @signedAt 103 729 103 729 103 243 coupon797 coupon796 0 1 0 3 rfl rfl rfl rfl k

theorem cell_346_729 (k : ℕ) : Options (346+729*k) := @directAt 346 729 346 729 coupon798 0 1 rfl rfl k

theorem cell_589_729 (k : ℕ) : Options (589+729*k) := @directAt 589 729 589 729 coupon799 0 1 rfl rfl k

theorem cell_103_243 : ∀ k, Options (103+243*k) :=
  split (r:=103) (m:=243) cell_103_729 cell_346_729 cell_589_729

theorem cell_184_243 (k : ℕ) : Options (184+243*k) := @directAt 184 243 184 243 coupon800 0 1 rfl rfl k

theorem cell_22_81 : ∀ k, Options (22+81*k) :=
  split (r:=22) (m:=81) cell_22_243 cell_103_243 cell_184_243

theorem cell_49_243 (k : ℕ) : Options (49+243*k) := @signedAt 49 243 49 243 49 243 coupon801 coupon802 0 1 0 1 rfl rfl rfl rfl k

theorem cell_130_243 (k : ℕ) : Options (130+243*k) := @directAt 130 243 130 243 coupon803 0 1 rfl rfl k

theorem cell_211_729 (k : ℕ) : Options (211+729*k) := @signedAt 211 729 211 729 211 729 coupon804 coupon805 0 1 0 1 rfl rfl rfl rfl k

theorem cell_454_6561 (k : ℕ) : Options (454+6561*k) := @directAt 454 6561 454 6561 coupon807 0 1 rfl rfl k

theorem cell_2641_6561 (k : ℕ) : Options (2641+6561*k) := @directAt 2641 6561 2641 6561 coupon808 0 1 rfl rfl k

theorem cell_4828_6561 (k : ℕ) : Options (4828+6561*k) := @signedAt 4828 6561 4828 6561 454 729 coupon809 coupon806 0 1 6 9 rfl rfl rfl rfl k

theorem cell_454_2187 : ∀ k, Options (454+2187*k) :=
  split (r:=454) (m:=2187) cell_454_6561 cell_2641_6561 cell_4828_6561

theorem cell_1183_6561 (k : ℕ) : Options (1183+6561*k) := @signedAt 1183 6561 1183 6561 454 729 coupon810 coupon806 0 1 1 9 rfl rfl rfl rfl k

theorem cell_3370_6561 (k : ℕ) : Options (3370+6561*k) := @signedAt 3370 6561 3370 6561 454 729 coupon811 coupon806 0 1 4 9 rfl rfl rfl rfl k

theorem cell_5557_6561 (k : ℕ) : Options (5557+6561*k) := @signedAt 5557 6561 5557 6561 454 729 coupon812 coupon806 0 1 7 9 rfl rfl rfl rfl k

theorem cell_1183_2187 : ∀ k, Options (1183+2187*k) :=
  split (r:=1183) (m:=2187) cell_1183_6561 cell_3370_6561 cell_5557_6561

theorem cell_1912_2187 (k : ℕ) : Options (1912+2187*k) := @signedAt 1912 2187 1912 2187 454 729 coupon813 coupon806 0 1 2 3 rfl rfl rfl rfl k

theorem cell_454_729 : ∀ k, Options (454+729*k) :=
  split (r:=454) (m:=729) cell_454_2187 cell_1183_2187 cell_1912_2187

theorem cell_697_729 (k : ℕ) : Options (697+729*k) := @directAt 697 729 697 729 coupon814 0 1 rfl rfl k

theorem cell_211_243 : ∀ k, Options (211+243*k) :=
  split (r:=211) (m:=243) cell_211_729 cell_454_729 cell_697_729

theorem cell_49_81 : ∀ k, Options (49+81*k) :=
  split (r:=49) (m:=81) cell_49_243 cell_130_243 cell_211_243

theorem cell_76_729 (k : ℕ) : Options (76+729*k) := @signedAt 76 729 76 729 76 729 coupon815 coupon816 0 1 0 1 rfl rfl rfl rfl k

theorem cell_319_2187 (k : ℕ) : Options (319+2187*k) := @directAt 319 2187 319 2187 coupon818 0 1 rfl rfl k

theorem cell_1048_6561 (k : ℕ) : Options (1048+6561*k) := @directAt 1048 6561 1048 6561 coupon819 0 1 rfl rfl k

theorem cell_3235_19683 (k : ℕ) : Options (3235+19683*k) := @directAt 3235 19683 3235 19683 coupon820 0 1 rfl rfl k

theorem cell_9796_19683 (k : ℕ) : Options (9796+19683*k) := @directAt 9796 19683 9796 19683 coupon821 0 1 rfl rfl k

theorem cell_16357_59049 (k : ℕ) : Options (16357+59049*k) := @directAt 16357 59049 16357 59049 coupon822 0 1 rfl rfl k

theorem cell_36040_59049 (k : ℕ) : Options (36040+59049*k) := @directAt 36040 59049 36040 59049 coupon823 0 1 rfl rfl k

theorem cell_55723_59049 (k : ℕ) : Options (55723+59049*k) := @directAt 55723 59049 55723 59049 coupon824 0 1 rfl rfl k

theorem cell_16357_19683 : ∀ k, Options (16357+19683*k) :=
  split (r:=16357) (m:=19683) cell_16357_59049 cell_36040_59049 cell_55723_59049

theorem cell_3235_6561 : ∀ k, Options (3235+6561*k) :=
  split (r:=3235) (m:=6561) cell_3235_19683 cell_9796_19683 cell_16357_19683

theorem cell_5422_6561 (k : ℕ) : Options (5422+6561*k) := @signedAt 5422 6561 319 729 5422 6561 coupon817 coupon825 7 9 0 1 rfl rfl rfl rfl k

theorem cell_1048_2187 : ∀ k, Options (1048+2187*k) :=
  split (r:=1048) (m:=2187) cell_1048_6561 cell_3235_6561 cell_5422_6561

theorem cell_1777_19683 (k : ℕ) : Options (1777+19683*k) := @directAt 1777 19683 1777 19683 coupon826 0 1 rfl rfl k

theorem cell_8338_19683 (k : ℕ) : Options (8338+19683*k) := @directAt 8338 19683 8338 19683 coupon827 0 1 rfl rfl k

theorem cell_14899_19683 (k : ℕ) : Options (14899+19683*k) := @directAt 14899 19683 14899 19683 coupon828 0 1 rfl rfl k

theorem cell_1777_6561 : ∀ k, Options (1777+6561*k) :=
  split (r:=1777) (m:=6561) cell_1777_19683 cell_8338_19683 cell_14899_19683

theorem cell_3964_19683 (k : ℕ) : Options (3964+19683*k) := @signedAt 3964 19683 319 729 3964 19683 coupon817 coupon829 5 27 0 1 rfl rfl rfl rfl k

theorem cell_10525_19683 (k : ℕ) : Options (10525+19683*k) := @signedAt 10525 19683 319 729 10525 19683 coupon817 coupon830 14 27 0 1 rfl rfl rfl rfl k

theorem cell_17086_19683 (k : ℕ) : Options (17086+19683*k) := @signedAt 17086 19683 319 729 17086 19683 coupon817 coupon831 23 27 0 1 rfl rfl rfl rfl k

theorem cell_3964_6561 : ∀ k, Options (3964+6561*k) :=
  split (r:=3964) (m:=6561) cell_3964_19683 cell_10525_19683 cell_17086_19683

theorem cell_6151_6561 (k : ℕ) : Options (6151+6561*k) := @signedAt 6151 6561 319 729 6151 6561 coupon817 coupon832 8 9 0 1 rfl rfl rfl rfl k

theorem cell_1777_2187 : ∀ k, Options (1777+2187*k) :=
  split (r:=1777) (m:=2187) cell_1777_6561 cell_3964_6561 cell_6151_6561

theorem cell_319_729 : ∀ k, Options (319+729*k) :=
  split (r:=319) (m:=729) cell_319_2187 cell_1048_2187 cell_1777_2187

theorem cell_562_6561 (k : ℕ) : Options (562+6561*k) := @directAt 562 6561 562 6561 coupon834 0 1 rfl rfl k

theorem cell_2749_6561 (k : ℕ) : Options (2749+6561*k) := @signedAt 2749 6561 2749 6561 562 2187 coupon835 coupon833 0 1 1 3 rfl rfl rfl rfl k

theorem cell_4936_6561 (k : ℕ) : Options (4936+6561*k) := @directAt 4936 6561 4936 6561 coupon836 0 1 rfl rfl k

theorem cell_562_2187 : ∀ k, Options (562+2187*k) :=
  split (r:=562) (m:=2187) cell_562_6561 cell_2749_6561 cell_4936_6561

theorem cell_1291_2187 (k : ℕ) : Options (1291+2187*k) := @directAt 1291 2187 1291 2187 coupon837 0 1 rfl rfl k

theorem cell_2020_2187 (k : ℕ) : Options (2020+2187*k) := @directAt 2020 2187 2020 2187 coupon838 0 1 rfl rfl k

theorem cell_562_729 : ∀ k, Options (562+729*k) :=
  split (r:=562) (m:=729) cell_562_2187 cell_1291_2187 cell_2020_2187

theorem cell_76_243 : ∀ k, Options (76+243*k) :=
  split (r:=76) (m:=243) cell_76_729 cell_319_729 cell_562_729

theorem cell_157_2187 (k : ℕ) : Options (157+2187*k) := @directAt 157 2187 157 2187 coupon839 0 1 rfl rfl k

theorem cell_886_6561 (k : ℕ) : Options (886+6561*k) := @directAt 886 6561 886 6561 coupon840 0 1 rfl rfl k

theorem cell_3073_6561 (k : ℕ) : Options (3073+6561*k) := @directAt 3073 6561 3073 6561 coupon841 0 1 rfl rfl k

theorem cell_5260_6561 (k : ℕ) : Options (5260+6561*k) := @directAt 5260 6561 5260 6561 coupon842 0 1 rfl rfl k

theorem cell_886_2187 : ∀ k, Options (886+2187*k) :=
  split (r:=886) (m:=2187) cell_886_6561 cell_3073_6561 cell_5260_6561

theorem cell_1615_6561 (k : ℕ) : Options (1615+6561*k) := @directAt 1615 6561 1615 6561 coupon843 0 1 rfl rfl k

theorem cell_3802_6561 (k : ℕ) : Options (3802+6561*k) := @directAt 3802 6561 3802 6561 coupon844 0 1 rfl rfl k

theorem cell_5989_6561 (k : ℕ) : Options (5989+6561*k) := @directAt 5989 6561 5989 6561 coupon845 0 1 rfl rfl k

theorem cell_1615_2187 : ∀ k, Options (1615+2187*k) :=
  split (r:=1615) (m:=2187) cell_1615_6561 cell_3802_6561 cell_5989_6561

theorem cell_157_729 : ∀ k, Options (157+729*k) :=
  split (r:=157) (m:=729) cell_157_2187 cell_886_2187 cell_1615_2187

theorem cell_400_2187 (k : ℕ) : Options (400+2187*k) := @directAt 400 2187 400 2187 coupon847 0 1 rfl rfl k

theorem cell_1129_2187 (k : ℕ) : Options (1129+2187*k) := @signedAt 1129 2187 1129 2187 400 729 coupon848 coupon846 0 1 1 3 rfl rfl rfl rfl k

theorem cell_1858_6561 (k : ℕ) : Options (1858+6561*k) := @signedAt 1858 6561 1858 6561 400 729 coupon849 coupon846 0 1 2 9 rfl rfl rfl rfl k

theorem cell_4045_6561 (k : ℕ) : Options (4045+6561*k) := @signedAt 4045 6561 4045 6561 400 729 coupon850 coupon846 0 1 5 9 rfl rfl rfl rfl k

theorem cell_6232_19683 (k : ℕ) : Options (6232+19683*k) := @directAt 6232 19683 6232 19683 coupon851 0 1 rfl rfl k

theorem cell_12793_19683 (k : ℕ) : Options (12793+19683*k) := @signedAt 12793 19683 12793 19683 400 729 coupon852 coupon846 0 1 17 27 rfl rfl rfl rfl k

theorem cell_19354_19683 (k : ℕ) : Options (19354+19683*k) := @directAt 19354 19683 19354 19683 coupon853 0 1 rfl rfl k

theorem cell_6232_6561 : ∀ k, Options (6232+6561*k) :=
  split (r:=6232) (m:=6561) cell_6232_19683 cell_12793_19683 cell_19354_19683

theorem cell_1858_2187 : ∀ k, Options (1858+2187*k) :=
  split (r:=1858) (m:=2187) cell_1858_6561 cell_4045_6561 cell_6232_6561

theorem cell_400_729 : ∀ k, Options (400+729*k) :=
  split (r:=400) (m:=729) cell_400_2187 cell_1129_2187 cell_1858_2187

theorem cell_643_6561 (k : ℕ) : Options (643+6561*k) := @signedAt 643 6561 643 6561 643 2187 coupon855 coupon854 0 1 0 3 rfl rfl rfl rfl k

theorem cell_2830_6561 (k : ℕ) : Options (2830+6561*k) := @signedAt 2830 6561 2830 6561 643 2187 coupon856 coupon854 0 1 1 3 rfl rfl rfl rfl k

theorem cell_5017_19683 (k : ℕ) : Options (5017+19683*k) := @directAt 5017 19683 5017 19683 coupon857 0 1 rfl rfl k

theorem cell_11578_19683 (k : ℕ) : Options (11578+19683*k) := @directAt 11578 19683 11578 19683 coupon858 0 1 rfl rfl k

theorem cell_18139_19683 (k : ℕ) : Options (18139+19683*k) := @directAt 18139 19683 18139 19683 coupon859 0 1 rfl rfl k

theorem cell_5017_6561 : ∀ k, Options (5017+6561*k) :=
  split (r:=5017) (m:=6561) cell_5017_19683 cell_11578_19683 cell_18139_19683

theorem cell_643_2187 : ∀ k, Options (643+2187*k) :=
  split (r:=643) (m:=2187) cell_643_6561 cell_2830_6561 cell_5017_6561

theorem cell_1372_2187 (k : ℕ) : Options (1372+2187*k) := @directAt 1372 2187 1372 2187 coupon860 0 1 rfl rfl k

theorem cell_2101_2187 (k : ℕ) : Options (2101+2187*k) := @directAt 2101 2187 2101 2187 coupon861 0 1 rfl rfl k

theorem cell_643_729 : ∀ k, Options (643+729*k) :=
  split (r:=643) (m:=729) cell_643_2187 cell_1372_2187 cell_2101_2187

theorem cell_157_243 : ∀ k, Options (157+243*k) :=
  split (r:=157) (m:=243) cell_157_729 cell_400_729 cell_643_729

theorem cell_238_6561 (k : ℕ) : Options (238+6561*k) := @signedAt 238 6561 238 6561 238 243 coupon863 coupon862 0 1 0 27 rfl rfl rfl rfl k

theorem cell_2425_6561 (k : ℕ) : Options (2425+6561*k) := @directAt 2425 6561 2425 6561 coupon864 0 1 rfl rfl k

theorem cell_4612_6561 (k : ℕ) : Options (4612+6561*k) := @directAt 4612 6561 4612 6561 coupon865 0 1 rfl rfl k

theorem cell_238_2187 : ∀ k, Options (238+2187*k) :=
  split (r:=238) (m:=2187) cell_238_6561 cell_2425_6561 cell_4612_6561

theorem cell_967_6561 (k : ℕ) : Options (967+6561*k) := @signedAt 967 6561 967 6561 238 243 coupon866 coupon862 0 1 3 27 rfl rfl rfl rfl k

theorem cell_3154_6561 (k : ℕ) : Options (3154+6561*k) := @directAt 3154 6561 3154 6561 coupon867 0 1 rfl rfl k

theorem cell_5341_6561 (k : ℕ) : Options (5341+6561*k) := @directAt 5341 6561 5341 6561 coupon868 0 1 rfl rfl k

theorem cell_967_2187 : ∀ k, Options (967+2187*k) :=
  split (r:=967) (m:=2187) cell_967_6561 cell_3154_6561 cell_5341_6561

theorem cell_1696_6561 (k : ℕ) : Options (1696+6561*k) := @signedAt 1696 6561 1696 6561 238 243 coupon869 coupon862 0 1 6 27 rfl rfl rfl rfl k

theorem cell_3883_6561 (k : ℕ) : Options (3883+6561*k) := @directAt 3883 6561 3883 6561 coupon870 0 1 rfl rfl k

theorem cell_6070_6561 (k : ℕ) : Options (6070+6561*k) := @directAt 6070 6561 6070 6561 coupon871 0 1 rfl rfl k

theorem cell_1696_2187 : ∀ k, Options (1696+2187*k) :=
  split (r:=1696) (m:=2187) cell_1696_6561 cell_3883_6561 cell_6070_6561

theorem cell_238_729 : ∀ k, Options (238+729*k) :=
  split (r:=238) (m:=729) cell_238_2187 cell_967_2187 cell_1696_2187

theorem cell_481_729 (k : ℕ) : Options (481+729*k) := @signedAt 481 729 481 729 238 243 coupon872 coupon862 0 1 1 3 rfl rfl rfl rfl k

theorem cell_724_6561 (k : ℕ) : Options (724+6561*k) := @directAt 724 6561 724 6561 coupon873 0 1 rfl rfl k

theorem cell_2911_6561 (k : ℕ) : Options (2911+6561*k) := @directAt 2911 6561 2911 6561 coupon874 0 1 rfl rfl k

theorem cell_5098_6561 (k : ℕ) : Options (5098+6561*k) := @directAt 5098 6561 5098 6561 coupon875 0 1 rfl rfl k

theorem cell_724_2187 : ∀ k, Options (724+2187*k) :=
  split (r:=724) (m:=2187) cell_724_6561 cell_2911_6561 cell_5098_6561

theorem cell_1453_2187 (k : ℕ) : Options (1453+2187*k) := @signedAt 1453 2187 1453 2187 238 243 coupon876 coupon862 0 1 5 9 rfl rfl rfl rfl k

theorem cell_2182_2187 (k : ℕ) : Options (2182+2187*k) := @directAt 2182 2187 2182 2187 coupon877 0 1 rfl rfl k

theorem cell_724_729 : ∀ k, Options (724+729*k) :=
  split (r:=724) (m:=729) cell_724_2187 cell_1453_2187 cell_2182_2187

theorem cell_238_243 : ∀ k, Options (238+243*k) :=
  split (r:=238) (m:=243) cell_238_729 cell_481_729 cell_724_729

theorem cell_76_81 : ∀ k, Options (76+81*k) :=
  split (r:=76) (m:=81) cell_76_243 cell_157_243 cell_238_243

theorem cell_22_27 : ∀ k, Options (22+27*k) :=
  split (r:=22) (m:=27) cell_22_81 cell_49_81 cell_76_81

end CollatzConjecture.Row314Exact62Coupons
