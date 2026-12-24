import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants04
import Collatz.Community.Ledger.Row314Exact62Grants05
import Collatz.Community.Ledger.Row314Exact62Grants06
import Collatz.Community.Ledger.Row314Exact62Grants07
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_21_729 (k : ℕ) : Options (21+729*k) := @directAt 21 729 21 729 coupon191 0 1 rfl rfl k

theorem cell_264_729 (k : ℕ) : Options (264+729*k) := @signedAt 264 729 264 729 21 243 coupon192 coupon190 0 1 1 3 rfl rfl rfl rfl k

theorem cell_507_729 (k : ℕ) : Options (507+729*k) := @signedAt 507 729 507 729 21 243 coupon193 coupon190 0 1 2 3 rfl rfl rfl rfl k

theorem cell_21_243 : ∀ k, Options (21+243*k) :=
  split (r:=21) (m:=243) cell_21_729 cell_264_729 cell_507_729

theorem cell_102_2187 (k : ℕ) : Options (102+2187*k) := @directAt 102 2187 102 2187 coupon195 0 1 rfl rfl k

theorem cell_831_2187 (k : ℕ) : Options (831+2187*k) := @directAt 831 2187 831 2187 coupon196 0 1 rfl rfl k

theorem cell_1560_59049 (k : ℕ) : Options (1560+59049*k) := @signedAt 1560 59049 102 729 1560 59049 coupon194 coupon197 2 81 0 1 rfl rfl rfl rfl k

theorem cell_21243_59049 (k : ℕ) : Options (21243+59049*k) := @directAt 21243 59049 21243 59049 coupon198 0 1 rfl rfl k

theorem cell_40926_59049 (k : ℕ) : Options (40926+59049*k) := @directAt 40926 59049 40926 59049 coupon199 0 1 rfl rfl k

theorem cell_1560_19683 : ∀ k, Options (1560+19683*k) :=
  split (r:=1560) (m:=19683) cell_1560_59049 cell_21243_59049 cell_40926_59049

theorem cell_8121_19683 (k : ℕ) : Options (8121+19683*k) := @signedAt 8121 19683 102 729 8121 19683 coupon194 coupon200 11 27 0 1 rfl rfl rfl rfl k

theorem cell_14682_19683 (k : ℕ) : Options (14682+19683*k) := @directAt 14682 19683 14682 19683 coupon201 0 1 rfl rfl k

theorem cell_1560_6561 : ∀ k, Options (1560+6561*k) :=
  split (r:=1560) (m:=6561) cell_1560_19683 cell_8121_19683 cell_14682_19683

theorem cell_3747_6561 (k : ℕ) : Options (3747+6561*k) := @directAt 3747 6561 3747 6561 coupon202 0 1 rfl rfl k

theorem cell_5934_19683 (k : ℕ) : Options (5934+19683*k) := @signedAt 5934 19683 102 729 5934 19683 coupon194 coupon203 8 27 0 1 rfl rfl rfl rfl k

theorem cell_12495_59049 (k : ℕ) : Options (12495+59049*k) := @directAt 12495 59049 12495 59049 coupon204 0 1 rfl rfl k

theorem cell_32178_59049 (k : ℕ) : Options (32178+59049*k) := @directAt 32178 59049 32178 59049 coupon205 0 1 rfl rfl k

theorem cell_51861_59049 (k : ℕ) : Options (51861+59049*k) := @directAt 51861 59049 51861 59049 coupon206 0 1 rfl rfl k

theorem cell_12495_19683 : ∀ k, Options (12495+19683*k) :=
  split (r:=12495) (m:=19683) cell_12495_59049 cell_32178_59049 cell_51861_59049

theorem cell_19056_19683 (k : ℕ) : Options (19056+19683*k) := @signedAt 19056 19683 102 729 19056 19683 coupon194 coupon207 26 27 0 1 rfl rfl rfl rfl k

theorem cell_5934_6561 : ∀ k, Options (5934+6561*k) :=
  split (r:=5934) (m:=6561) cell_5934_19683 cell_12495_19683 cell_19056_19683

theorem cell_1560_2187 : ∀ k, Options (1560+2187*k) :=
  split (r:=1560) (m:=2187) cell_1560_6561 cell_3747_6561 cell_5934_6561

theorem cell_102_729 : ∀ k, Options (102+729*k) :=
  split (r:=102) (m:=729) cell_102_2187 cell_831_2187 cell_1560_2187

theorem cell_345_19683 (k : ℕ) : Options (345+19683*k) := @directAt 345 19683 345 19683 coupon208 0 1 rfl rfl k

theorem cell_6906_19683 (k : ℕ) : Options (6906+19683*k) := @directAt 6906 19683 6906 19683 coupon209 0 1 rfl rfl k

theorem cell_13467_19683 (k : ℕ) : Options (13467+19683*k) := @directAt 13467 19683 13467 19683 coupon210 0 1 rfl rfl k

theorem cell_345_6561 : ∀ k, Options (345+6561*k) :=
  split (r:=345) (m:=6561) cell_345_19683 cell_6906_19683 cell_13467_19683

theorem cell_2532_6561 (k : ℕ) : Options (2532+6561*k) := @directAt 2532 6561 2532 6561 coupon211 0 1 rfl rfl k

theorem cell_4719_19683 (k : ℕ) : Options (4719+19683*k) := @directAt 4719 19683 4719 19683 coupon212 0 1 rfl rfl k

theorem cell_11280_19683 (k : ℕ) : Options (11280+19683*k) := @directAt 11280 19683 11280 19683 coupon213 0 1 rfl rfl k

theorem cell_17841_19683 (k : ℕ) : Options (17841+19683*k) := @directAt 17841 19683 17841 19683 coupon214 0 1 rfl rfl k

theorem cell_4719_6561 : ∀ k, Options (4719+6561*k) :=
  split (r:=4719) (m:=6561) cell_4719_19683 cell_11280_19683 cell_17841_19683

theorem cell_345_2187 : ∀ k, Options (345+2187*k) :=
  split (r:=345) (m:=2187) cell_345_6561 cell_2532_6561 cell_4719_6561

theorem cell_1074_2187 (k : ℕ) : Options (1074+2187*k) := @directAt 1074 2187 1074 2187 coupon215 0 1 rfl rfl k

theorem cell_1803_59049 (k : ℕ) : Options (1803+59049*k) := @directAt 1803 59049 1803 59049 coupon216 0 1 rfl rfl k

theorem cell_21486_59049 (k : ℕ) : Options (21486+59049*k) := @directAt 21486 59049 21486 59049 coupon217 0 1 rfl rfl k

theorem cell_41169_59049 (k : ℕ) : Options (41169+59049*k) := @directAt 41169 59049 41169 59049 coupon218 0 1 rfl rfl k

theorem cell_1803_19683 : ∀ k, Options (1803+19683*k) :=
  split (r:=1803) (m:=19683) cell_1803_59049 cell_21486_59049 cell_41169_59049

theorem cell_8364_19683 (k : ℕ) : Options (8364+19683*k) := @directAt 8364 19683 8364 19683 coupon219 0 1 rfl rfl k

theorem cell_14925_19683 (k : ℕ) : Options (14925+19683*k) := @directAt 14925 19683 14925 19683 coupon220 0 1 rfl rfl k

theorem cell_1803_6561 : ∀ k, Options (1803+6561*k) :=
  split (r:=1803) (m:=6561) cell_1803_19683 cell_8364_19683 cell_14925_19683

theorem cell_3990_6561 (k : ℕ) : Options (3990+6561*k) := @signedAt 3990 6561 3990 6561 3990 6561 coupon221 coupon222 0 1 0 1 rfl rfl rfl rfl k

theorem cell_6177_19683 (k : ℕ) : Options (6177+19683*k) := @directAt 6177 19683 6177 19683 coupon223 0 1 rfl rfl k

theorem cell_12738_19683 (k : ℕ) : Options (12738+19683*k) := @directAt 12738 19683 12738 19683 coupon224 0 1 rfl rfl k

theorem cell_19299_19683 (k : ℕ) : Options (19299+19683*k) := @directAt 19299 19683 19299 19683 coupon225 0 1 rfl rfl k

theorem cell_6177_6561 : ∀ k, Options (6177+6561*k) :=
  split (r:=6177) (m:=6561) cell_6177_19683 cell_12738_19683 cell_19299_19683

theorem cell_1803_2187 : ∀ k, Options (1803+2187*k) :=
  split (r:=1803) (m:=2187) cell_1803_6561 cell_3990_6561 cell_6177_6561

theorem cell_345_729 : ∀ k, Options (345+729*k) :=
  split (r:=345) (m:=729) cell_345_2187 cell_1074_2187 cell_1803_2187

theorem cell_588_6561 (k : ℕ) : Options (588+6561*k) := @signedAt 588 6561 588 6561 588 729 coupon227 coupon226 0 1 0 9 rfl rfl rfl rfl k

theorem cell_2775_6561 (k : ℕ) : Options (2775+6561*k) := @directAt 2775 6561 2775 6561 coupon228 0 1 rfl rfl k

theorem cell_4962_6561 (k : ℕ) : Options (4962+6561*k) := @signedAt 4962 6561 4962 6561 588 729 coupon229 coupon226 0 1 6 9 rfl rfl rfl rfl k

theorem cell_588_2187 : ∀ k, Options (588+2187*k) :=
  split (r:=588) (m:=2187) cell_588_6561 cell_2775_6561 cell_4962_6561

theorem cell_1317_2187 (k : ℕ) : Options (1317+2187*k) := @directAt 1317 2187 1317 2187 coupon230 0 1 rfl rfl k

theorem cell_2046_2187 (k : ℕ) : Options (2046+2187*k) := @directAt 2046 2187 2046 2187 coupon231 0 1 rfl rfl k

theorem cell_588_729 : ∀ k, Options (588+729*k) :=
  split (r:=588) (m:=729) cell_588_2187 cell_1317_2187 cell_2046_2187

theorem cell_102_243 : ∀ k, Options (102+243*k) :=
  split (r:=102) (m:=243) cell_102_729 cell_345_729 cell_588_729

theorem cell_183_2187 (k : ℕ) : Options (183+2187*k) := @directAt 183 2187 183 2187 coupon232 0 1 rfl rfl k

theorem cell_912_19683 (k : ℕ) : Options (912+19683*k) := @directAt 912 19683 912 19683 coupon233 0 1 rfl rfl k

theorem cell_7473_59049 (k : ℕ) : Options (7473+59049*k) := @directAt 7473 59049 7473 59049 coupon235 0 1 rfl rfl k

theorem cell_27156_59049 (k : ℕ) : Options (27156+59049*k) := @directAt 27156 59049 27156 59049 coupon236 0 1 rfl rfl k

theorem cell_46839_59049 (k : ℕ) : Options (46839+59049*k) := @signedAt 46839 59049 7473 19683 46839 59049 coupon234 coupon237 2 3 0 1 rfl rfl rfl rfl k

theorem cell_7473_19683 : ∀ k, Options (7473+19683*k) :=
  split (r:=7473) (m:=19683) cell_7473_59049 cell_27156_59049 cell_46839_59049

theorem cell_14034_19683 (k : ℕ) : Options (14034+19683*k) := @directAt 14034 19683 14034 19683 coupon238 0 1 rfl rfl k

theorem cell_912_6561 : ∀ k, Options (912+6561*k) :=
  split (r:=912) (m:=6561) cell_912_19683 cell_7473_19683 cell_14034_19683

theorem cell_3099_19683 (k : ℕ) : Options (3099+19683*k) := @directAt 3099 19683 3099 19683 coupon239 0 1 rfl rfl k

theorem cell_9660_59049 (k : ℕ) : Options (9660+59049*k) := @directAt 9660 59049 9660 59049 coupon240 0 1 rfl rfl k

theorem cell_29343_59049 (k : ℕ) : Options (29343+59049*k) := @directAt 29343 59049 29343 59049 coupon241 0 1 rfl rfl k

theorem cell_49026_59049 (k : ℕ) : Options (49026+59049*k) := @directAt 49026 59049 49026 59049 coupon242 0 1 rfl rfl k

theorem cell_9660_19683 : ∀ k, Options (9660+19683*k) :=
  split (r:=9660) (m:=19683) cell_9660_59049 cell_29343_59049 cell_49026_59049

theorem cell_16221_19683 (k : ℕ) : Options (16221+19683*k) := @directAt 16221 19683 16221 19683 coupon243 0 1 rfl rfl k

theorem cell_3099_6561 : ∀ k, Options (3099+6561*k) :=
  split (r:=3099) (m:=6561) cell_3099_19683 cell_9660_19683 cell_16221_19683

theorem cell_5286_6561 (k : ℕ) : Options (5286+6561*k) := @directAt 5286 6561 5286 6561 coupon244 0 1 rfl rfl k

theorem cell_912_2187 : ∀ k, Options (912+2187*k) :=
  split (r:=912) (m:=2187) cell_912_6561 cell_3099_6561 cell_5286_6561

theorem cell_1641_6561 (k : ℕ) : Options (1641+6561*k) := @directAt 1641 6561 1641 6561 coupon245 0 1 rfl rfl k

theorem cell_3828_6561 (k : ℕ) : Options (3828+6561*k) := @directAt 3828 6561 3828 6561 coupon246 0 1 rfl rfl k

theorem cell_6015_6561 (k : ℕ) : Options (6015+6561*k) := @directAt 6015 6561 6015 6561 coupon247 0 1 rfl rfl k

theorem cell_1641_2187 : ∀ k, Options (1641+2187*k) :=
  split (r:=1641) (m:=2187) cell_1641_6561 cell_3828_6561 cell_6015_6561

theorem cell_183_729 : ∀ k, Options (183+729*k) :=
  split (r:=183) (m:=729) cell_183_2187 cell_912_2187 cell_1641_2187

theorem cell_426_729 (k : ℕ) : Options (426+729*k) := @directAt 426 729 426 729 coupon248 0 1 rfl rfl k

theorem cell_669_6561 (k : ℕ) : Options (669+6561*k) := @directAt 669 6561 669 6561 coupon250 0 1 rfl rfl k

theorem cell_2856_6561 (k : ℕ) : Options (2856+6561*k) := @directAt 2856 6561 2856 6561 coupon251 0 1 rfl rfl k

theorem cell_5043_6561 (k : ℕ) : Options (5043+6561*k) := @directAt 5043 6561 5043 6561 coupon252 0 1 rfl rfl k

theorem cell_669_2187 : ∀ k, Options (669+2187*k) :=
  split (r:=669) (m:=2187) cell_669_6561 cell_2856_6561 cell_5043_6561

theorem cell_1398_2187 (k : ℕ) : Options (1398+2187*k) := @directAt 1398 2187 1398 2187 coupon253 0 1 rfl rfl k

theorem cell_2127_6561 (k : ℕ) : Options (2127+6561*k) := @directAt 2127 6561 2127 6561 coupon254 0 1 rfl rfl k

theorem cell_4314_19683 (k : ℕ) : Options (4314+19683*k) := @signedAt 4314 19683 4314 19683 669 729 coupon255 coupon249 0 1 5 27 rfl rfl rfl rfl k

theorem cell_10875_19683 (k : ℕ) : Options (10875+19683*k) := @directAt 10875 19683 10875 19683 coupon256 0 1 rfl rfl k

theorem cell_17436_19683 (k : ℕ) : Options (17436+19683*k) := @directAt 17436 19683 17436 19683 coupon257 0 1 rfl rfl k

theorem cell_4314_6561 : ∀ k, Options (4314+6561*k) :=
  split (r:=4314) (m:=6561) cell_4314_19683 cell_10875_19683 cell_17436_19683

theorem cell_6501_19683 (k : ℕ) : Options (6501+19683*k) := @signedAt 6501 19683 6501 19683 669 729 coupon258 coupon249 0 1 8 27 rfl rfl rfl rfl k

theorem cell_13062_19683 (k : ℕ) : Options (13062+19683*k) := @directAt 13062 19683 13062 19683 coupon259 0 1 rfl rfl k

theorem cell_19623_19683 (k : ℕ) : Options (19623+19683*k) := @signedAt 19623 19683 19623 19683 669 729 coupon260 coupon249 0 1 26 27 rfl rfl rfl rfl k

theorem cell_6501_6561 : ∀ k, Options (6501+6561*k) :=
  split (r:=6501) (m:=6561) cell_6501_19683 cell_13062_19683 cell_19623_19683

theorem cell_2127_2187 : ∀ k, Options (2127+2187*k) :=
  split (r:=2127) (m:=2187) cell_2127_6561 cell_4314_6561 cell_6501_6561

theorem cell_669_729 : ∀ k, Options (669+729*k) :=
  split (r:=669) (m:=729) cell_669_2187 cell_1398_2187 cell_2127_2187

theorem cell_183_243 : ∀ k, Options (183+243*k) :=
  split (r:=183) (m:=243) cell_183_729 cell_426_729 cell_669_729

theorem cell_21_81 : ∀ k, Options (21+81*k) :=
  split (r:=21) (m:=81) cell_21_243 cell_102_243 cell_183_243

theorem cell_48_243 (k : ℕ) : Options (48+243*k) := @directAt 48 243 48 243 coupon261 0 1 rfl rfl k

theorem cell_129_243 (k : ℕ) : Options (129+243*k) := @directAt 129 243 129 243 coupon262 0 1 rfl rfl k

theorem cell_210_729 (k : ℕ) : Options (210+729*k) := @directAt 210 729 210 729 coupon263 0 1 rfl rfl k

theorem cell_453_2187 (k : ℕ) : Options (453+2187*k) := @directAt 453 2187 453 2187 coupon264 0 1 rfl rfl k

theorem cell_1182_6561 (k : ℕ) : Options (1182+6561*k) := @directAt 1182 6561 1182 6561 coupon265 0 1 rfl rfl k

theorem cell_3369_6561 (k : ℕ) : Options (3369+6561*k) := @directAt 3369 6561 3369 6561 coupon266 0 1 rfl rfl k

theorem cell_5556_6561 (k : ℕ) : Options (5556+6561*k) := @directAt 5556 6561 5556 6561 coupon267 0 1 rfl rfl k

theorem cell_1182_2187 : ∀ k, Options (1182+2187*k) :=
  split (r:=1182) (m:=2187) cell_1182_6561 cell_3369_6561 cell_5556_6561

theorem cell_1911_6561 (k : ℕ) : Options (1911+6561*k) := @directAt 1911 6561 1911 6561 coupon268 0 1 rfl rfl k

theorem cell_4098_19683 (k : ℕ) : Options (4098+19683*k) := @directAt 4098 19683 4098 19683 coupon269 0 1 rfl rfl k

theorem cell_10659_19683 (k : ℕ) : Options (10659+19683*k) := @signedAt 10659 19683 10659 19683 10659 19683 coupon270 coupon271 0 1 0 1 rfl rfl rfl rfl k

theorem cell_17220_19683 (k : ℕ) : Options (17220+19683*k) := @directAt 17220 19683 17220 19683 coupon272 0 1 rfl rfl k

theorem cell_4098_6561 : ∀ k, Options (4098+6561*k) :=
  split (r:=4098) (m:=6561) cell_4098_19683 cell_10659_19683 cell_17220_19683

theorem cell_6285_19683 (k : ℕ) : Options (6285+19683*k) := @directAt 6285 19683 6285 19683 coupon273 0 1 rfl rfl k

theorem cell_12846_19683 (k : ℕ) : Options (12846+19683*k) := @directAt 12846 19683 12846 19683 coupon274 0 1 rfl rfl k

theorem cell_19407_19683 (k : ℕ) : Options (19407+19683*k) := @directAt 19407 19683 19407 19683 coupon275 0 1 rfl rfl k

theorem cell_6285_6561 : ∀ k, Options (6285+6561*k) :=
  split (r:=6285) (m:=6561) cell_6285_19683 cell_12846_19683 cell_19407_19683

theorem cell_1911_2187 : ∀ k, Options (1911+2187*k) :=
  split (r:=1911) (m:=2187) cell_1911_6561 cell_4098_6561 cell_6285_6561

theorem cell_453_729 : ∀ k, Options (453+729*k) :=
  split (r:=453) (m:=729) cell_453_2187 cell_1182_2187 cell_1911_2187

theorem cell_696_729 (k : ℕ) : Options (696+729*k) := @signedAt 696 729 696 729 696 729 coupon276 coupon277 0 1 0 1 rfl rfl rfl rfl k

theorem cell_210_243 : ∀ k, Options (210+243*k) :=
  split (r:=210) (m:=243) cell_210_729 cell_453_729 cell_696_729

theorem cell_48_81 : ∀ k, Options (48+81*k) :=
  split (r:=48) (m:=81) cell_48_243 cell_129_243 cell_210_243

theorem cell_75_243 (k : ℕ) : Options (75+243*k) := @directAt 75 243 75 243 coupon278 0 1 rfl rfl k

theorem cell_156_2187 (k : ℕ) : Options (156+2187*k) := @signedAt 156 2187 156 243 156 2187 coupon279 coupon280 0 9 0 1 rfl rfl rfl rfl k

theorem cell_885_2187 (k : ℕ) : Options (885+2187*k) := @directAt 885 2187 885 2187 coupon281 0 1 rfl rfl k

theorem cell_1614_2187 (k : ℕ) : Options (1614+2187*k) := @directAt 1614 2187 1614 2187 coupon282 0 1 rfl rfl k

theorem cell_156_729 : ∀ k, Options (156+729*k) :=
  split (r:=156) (m:=729) cell_156_2187 cell_885_2187 cell_1614_2187

theorem cell_399_729 (k : ℕ) : Options (399+729*k) := @directAt 399 729 399 729 coupon283 0 1 rfl rfl k

theorem cell_642_2187 (k : ℕ) : Options (642+2187*k) := @directAt 642 2187 642 2187 coupon284 0 1 rfl rfl k

theorem cell_1371_2187 (k : ℕ) : Options (1371+2187*k) := @directAt 1371 2187 1371 2187 coupon285 0 1 rfl rfl k

theorem cell_2100_2187 (k : ℕ) : Options (2100+2187*k) := @directAt 2100 2187 2100 2187 coupon286 0 1 rfl rfl k

theorem cell_642_729 : ∀ k, Options (642+729*k) :=
  split (r:=642) (m:=729) cell_642_2187 cell_1371_2187 cell_2100_2187

theorem cell_156_243 : ∀ k, Options (156+243*k) :=
  split (r:=156) (m:=243) cell_156_729 cell_399_729 cell_642_729

theorem cell_237_243 (k : ℕ) : Options (237+243*k) := @signedAt 237 243 237 243 237 243 coupon287 coupon288 0 1 0 1 rfl rfl rfl rfl k

theorem cell_75_81 : ∀ k, Options (75+81*k) :=
  split (r:=75) (m:=81) cell_75_243 cell_156_243 cell_237_243

theorem cell_21_27 : ∀ k, Options (21+27*k) :=
  split (r:=21) (m:=27) cell_21_81 cell_48_81 cell_75_81

end CollatzConjecture.Row314Exact62Coupons
