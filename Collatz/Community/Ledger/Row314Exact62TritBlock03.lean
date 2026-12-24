import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants02
import Collatz.Community.Ledger.Row314Exact62Grants03
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_3_243 (k : ℕ) : Options (3+243*k) := @directAt 3 243 3 243 coupon88 0 1 rfl rfl k

theorem cell_84_243 (k : ℕ) : Options (84+243*k) := @directAt 84 243 84 243 coupon89 0 1 rfl rfl k

theorem cell_165_243 (k : ℕ) : Options (165+243*k) := @directAt 165 243 165 243 coupon90 0 1 rfl rfl k

theorem cell_3_81 : ∀ k, Options (3+81*k) :=
  split (r:=3) (m:=81) cell_3_243 cell_84_243 cell_165_243

theorem cell_30_243 (k : ℕ) : Options (30+243*k) := @directAt 30 243 30 243 coupon91 0 1 rfl rfl k

theorem cell_111_729 (k : ℕ) : Options (111+729*k) := @directAt 111 729 111 729 coupon92 0 1 rfl rfl k

theorem cell_354_729 (k : ℕ) : Options (354+729*k) := @signedAt 354 729 354 729 354 729 coupon93 coupon94 0 1 0 1 rfl rfl rfl rfl k

theorem cell_597_729 (k : ℕ) : Options (597+729*k) := @directAt 597 729 597 729 coupon95 0 1 rfl rfl k

theorem cell_111_243 : ∀ k, Options (111+243*k) :=
  split (r:=111) (m:=243) cell_111_729 cell_354_729 cell_597_729

theorem cell_192_2187 (k : ℕ) : Options (192+2187*k) := @directAt 192 2187 192 2187 coupon96 0 1 rfl rfl k

theorem cell_921_6561 (k : ℕ) : Options (921+6561*k) := @signedAt 921 6561 921 6561 921 2187 coupon98 coupon97 0 1 0 3 rfl rfl rfl rfl k

theorem cell_3108_6561 (k : ℕ) : Options (3108+6561*k) := @signedAt 3108 6561 3108 6561 921 2187 coupon99 coupon97 0 1 1 3 rfl rfl rfl rfl k

theorem cell_5295_6561 (k : ℕ) : Options (5295+6561*k) := @signedAt 5295 6561 5295 6561 921 2187 coupon100 coupon97 0 1 2 3 rfl rfl rfl rfl k

theorem cell_921_2187 : ∀ k, Options (921+2187*k) :=
  split (r:=921) (m:=2187) cell_921_6561 cell_3108_6561 cell_5295_6561

theorem cell_1650_2187 (k : ℕ) : Options (1650+2187*k) := @directAt 1650 2187 1650 2187 coupon101 0 1 rfl rfl k

theorem cell_192_729 : ∀ k, Options (192+729*k) :=
  split (r:=192) (m:=729) cell_192_2187 cell_921_2187 cell_1650_2187

theorem cell_435_729 (k : ℕ) : Options (435+729*k) := @directAt 435 729 435 729 coupon102 0 1 rfl rfl k

theorem cell_678_2187 (k : ℕ) : Options (678+2187*k) := @directAt 678 2187 678 2187 coupon103 0 1 rfl rfl k

theorem cell_1407_2187 (k : ℕ) : Options (1407+2187*k) := @signedAt 1407 2187 1407 2187 1407 2187 coupon104 coupon105 0 1 0 1 rfl rfl rfl rfl k

theorem cell_2136_6561 (k : ℕ) : Options (2136+6561*k) := @directAt 2136 6561 2136 6561 coupon107 0 1 rfl rfl k

theorem cell_4323_6561 (k : ℕ) : Options (4323+6561*k) := @signedAt 4323 6561 4323 6561 2136 2187 coupon108 coupon106 0 1 1 3 rfl rfl rfl rfl k

theorem cell_6510_19683 (k : ℕ) : Options (6510+19683*k) := @signedAt 6510 19683 6510 19683 2136 2187 coupon109 coupon106 0 1 2 9 rfl rfl rfl rfl k

theorem cell_13071_19683 (k : ℕ) : Options (13071+19683*k) := @signedAt 13071 19683 13071 19683 2136 2187 coupon110 coupon106 0 1 5 9 rfl rfl rfl rfl k

theorem cell_19632_19683 (k : ℕ) : Options (19632+19683*k) := @directAt 19632 19683 19632 19683 coupon111 0 1 rfl rfl k

theorem cell_6510_6561 : ∀ k, Options (6510+6561*k) :=
  split (r:=6510) (m:=6561) cell_6510_19683 cell_13071_19683 cell_19632_19683

theorem cell_2136_2187 : ∀ k, Options (2136+2187*k) :=
  split (r:=2136) (m:=2187) cell_2136_6561 cell_4323_6561 cell_6510_6561

theorem cell_678_729 : ∀ k, Options (678+729*k) :=
  split (r:=678) (m:=729) cell_678_2187 cell_1407_2187 cell_2136_2187

theorem cell_192_243 : ∀ k, Options (192+243*k) :=
  split (r:=192) (m:=243) cell_192_729 cell_435_729 cell_678_729

theorem cell_30_81 : ∀ k, Options (30+81*k) :=
  split (r:=30) (m:=81) cell_30_243 cell_111_243 cell_192_243

theorem cell_57_729 (k : ℕ) : Options (57+729*k) := @directAt 57 729 57 729 coupon113 0 1 rfl rfl k

theorem cell_300_729 (k : ℕ) : Options (300+729*k) := @directAt 300 729 300 729 coupon114 0 1 rfl rfl k

theorem cell_543_729 (k : ℕ) : Options (543+729*k) := @signedAt 543 729 57 243 543 729 coupon112 coupon115 2 3 0 1 rfl rfl rfl rfl k

theorem cell_57_243 : ∀ k, Options (57+243*k) :=
  split (r:=57) (m:=243) cell_57_729 cell_300_729 cell_543_729

theorem cell_138_729 (k : ℕ) : Options (138+729*k) := @directAt 138 729 138 729 coupon116 0 1 rfl rfl k

theorem cell_381_19683 (k : ℕ) : Options (381+19683*k) := @directAt 381 19683 381 19683 coupon118 0 1 rfl rfl k

theorem cell_6942_19683 (k : ℕ) : Options (6942+19683*k) := @directAt 6942 19683 6942 19683 coupon119 0 1 rfl rfl k

theorem cell_13503_19683 (k : ℕ) : Options (13503+19683*k) := @directAt 13503 19683 13503 19683 coupon120 0 1 rfl rfl k

theorem cell_381_6561 : ∀ k, Options (381+6561*k) :=
  split (r:=381) (m:=6561) cell_381_19683 cell_6942_19683 cell_13503_19683

theorem cell_2568_19683 (k : ℕ) : Options (2568+19683*k) := @signedAt 2568 19683 381 729 2568 19683 coupon117 coupon121 3 27 0 1 rfl rfl rfl rfl k

theorem cell_9129_19683 (k : ℕ) : Options (9129+19683*k) := @directAt 9129 19683 9129 19683 coupon122 0 1 rfl rfl k

theorem cell_15690_19683 (k : ℕ) : Options (15690+19683*k) := @directAt 15690 19683 15690 19683 coupon123 0 1 rfl rfl k

theorem cell_2568_6561 : ∀ k, Options (2568+6561*k) :=
  split (r:=2568) (m:=6561) cell_2568_19683 cell_9129_19683 cell_15690_19683

theorem cell_4755_59049 (k : ℕ) : Options (4755+59049*k) := @directAt 4755 59049 4755 59049 coupon124 0 1 rfl rfl k

theorem cell_24438_59049 (k : ℕ) : Options (24438+59049*k) := @directAt 24438 59049 24438 59049 coupon125 0 1 rfl rfl k

theorem cell_44121_59049 (k : ℕ) : Options (44121+59049*k) := @directAt 44121 59049 44121 59049 coupon126 0 1 rfl rfl k

theorem cell_4755_19683 : ∀ k, Options (4755+19683*k) :=
  split (r:=4755) (m:=19683) cell_4755_59049 cell_24438_59049 cell_44121_59049

theorem cell_11316_59049 (k : ℕ) : Options (11316+59049*k) := @directAt 11316 59049 11316 59049 coupon127 0 1 rfl rfl k

theorem cell_30999_59049 (k : ℕ) : Options (30999+59049*k) := @directAt 30999 59049 30999 59049 coupon128 0 1 rfl rfl k

theorem cell_50682_59049 (k : ℕ) : Options (50682+59049*k) := @directAt 50682 59049 50682 59049 coupon129 0 1 rfl rfl k

theorem cell_11316_19683 : ∀ k, Options (11316+19683*k) :=
  split (r:=11316) (m:=19683) cell_11316_59049 cell_30999_59049 cell_50682_59049

theorem cell_17877_19683 (k : ℕ) : Options (17877+19683*k) := @signedAt 17877 19683 381 729 17877 19683 coupon117 coupon130 24 27 0 1 rfl rfl rfl rfl k

theorem cell_4755_6561 : ∀ k, Options (4755+6561*k) :=
  split (r:=4755) (m:=6561) cell_4755_19683 cell_11316_19683 cell_17877_19683

theorem cell_381_2187 : ∀ k, Options (381+2187*k) :=
  split (r:=381) (m:=2187) cell_381_6561 cell_2568_6561 cell_4755_6561

theorem cell_1110_2187 (k : ℕ) : Options (1110+2187*k) := @directAt 1110 2187 1110 2187 coupon131 0 1 rfl rfl k

theorem cell_1839_6561 (k : ℕ) : Options (1839+6561*k) := @directAt 1839 6561 1839 6561 coupon132 0 1 rfl rfl k

theorem cell_4026_6561 (k : ℕ) : Options (4026+6561*k) := @signedAt 4026 6561 381 729 4026 6561 coupon117 coupon133 5 9 0 1 rfl rfl rfl rfl k

theorem cell_6213_6561 (k : ℕ) : Options (6213+6561*k) := @signedAt 6213 6561 381 729 6213 6561 coupon117 coupon134 8 9 0 1 rfl rfl rfl rfl k

theorem cell_1839_2187 : ∀ k, Options (1839+2187*k) :=
  split (r:=1839) (m:=2187) cell_1839_6561 cell_4026_6561 cell_6213_6561

theorem cell_381_729 : ∀ k, Options (381+729*k) :=
  split (r:=381) (m:=729) cell_381_2187 cell_1110_2187 cell_1839_2187

theorem cell_624_2187 (k : ℕ) : Options (624+2187*k) := @directAt 624 2187 624 2187 coupon135 0 1 rfl rfl k

theorem cell_1353_2187 (k : ℕ) : Options (1353+2187*k) := @directAt 1353 2187 1353 2187 coupon136 0 1 rfl rfl k

theorem cell_2082_6561 (k : ℕ) : Options (2082+6561*k) := @directAt 2082 6561 2082 6561 coupon137 0 1 rfl rfl k

theorem cell_4269_6561 (k : ℕ) : Options (4269+6561*k) := @directAt 4269 6561 4269 6561 coupon138 0 1 rfl rfl k

theorem cell_6456_19683 (k : ℕ) : Options (6456+19683*k) := @directAt 6456 19683 6456 19683 coupon139 0 1 rfl rfl k

theorem cell_13017_19683 (k : ℕ) : Options (13017+19683*k) := @directAt 13017 19683 13017 19683 coupon140 0 1 rfl rfl k

theorem cell_19578_59049 (k : ℕ) : Options (19578+59049*k) := @signedAt 19578 59049 19578 59049 19578 59049 coupon141 coupon142 0 1 0 1 rfl rfl rfl rfl k

theorem cell_39261_59049 (k : ℕ) : Options (39261+59049*k) := @directAt 39261 59049 39261 59049 coupon143 0 1 rfl rfl k

theorem cell_58944_59049 (k : ℕ) : Options (58944+59049*k) := @directAt 58944 59049 58944 59049 coupon144 0 1 rfl rfl k

theorem cell_19578_19683 : ∀ k, Options (19578+19683*k) :=
  split (r:=19578) (m:=19683) cell_19578_59049 cell_39261_59049 cell_58944_59049

theorem cell_6456_6561 : ∀ k, Options (6456+6561*k) :=
  split (r:=6456) (m:=6561) cell_6456_19683 cell_13017_19683 cell_19578_19683

theorem cell_2082_2187 : ∀ k, Options (2082+2187*k) :=
  split (r:=2082) (m:=2187) cell_2082_6561 cell_4269_6561 cell_6456_6561

theorem cell_624_729 : ∀ k, Options (624+729*k) :=
  split (r:=624) (m:=729) cell_624_2187 cell_1353_2187 cell_2082_2187

theorem cell_138_243 : ∀ k, Options (138+243*k) :=
  split (r:=138) (m:=243) cell_138_729 cell_381_729 cell_624_729

theorem cell_219_2187 (k : ℕ) : Options (219+2187*k) := @directAt 219 2187 219 2187 coupon146 0 1 rfl rfl k

theorem cell_948_2187 (k : ℕ) : Options (948+2187*k) := @signedAt 948 2187 948 2187 219 243 coupon147 coupon145 0 1 3 9 rfl rfl rfl rfl k

theorem cell_1677_2187 (k : ℕ) : Options (1677+2187*k) := @directAt 1677 2187 1677 2187 coupon148 0 1 rfl rfl k

theorem cell_219_729 : ∀ k, Options (219+729*k) :=
  split (r:=219) (m:=729) cell_219_2187 cell_948_2187 cell_1677_2187

theorem cell_462_729 (k : ℕ) : Options (462+729*k) := @directAt 462 729 462 729 coupon149 0 1 rfl rfl k

theorem cell_705_729 (k : ℕ) : Options (705+729*k) := @directAt 705 729 705 729 coupon150 0 1 rfl rfl k

theorem cell_219_243 : ∀ k, Options (219+243*k) :=
  split (r:=219) (m:=243) cell_219_729 cell_462_729 cell_705_729

theorem cell_57_81 : ∀ k, Options (57+81*k) :=
  split (r:=57) (m:=81) cell_57_243 cell_138_243 cell_219_243

theorem cell_3_27 : ∀ k, Options (3+27*k) :=
  split (r:=3) (m:=27) cell_3_81 cell_30_81 cell_57_81

end CollatzConjecture.Row314Exact62Coupons
