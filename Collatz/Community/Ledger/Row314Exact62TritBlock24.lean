import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants07
import Collatz.Community.Ledger.Row314Exact62Grants08
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_24_243 (k : ℕ) : Options (24+243*k) := @directAt 24 243 24 243 coupon291 0 1 rfl rfl k

theorem cell_105_2187 (k : ℕ) : Options (105+2187*k) := @directAt 105 2187 105 2187 coupon293 0 1 rfl rfl k

theorem cell_834_6561 (k : ℕ) : Options (834+6561*k) := @directAt 834 6561 834 6561 coupon294 0 1 rfl rfl k

theorem cell_3021_6561 (k : ℕ) : Options (3021+6561*k) := @directAt 3021 6561 3021 6561 coupon295 0 1 rfl rfl k

theorem cell_5208_6561 (k : ℕ) : Options (5208+6561*k) := @directAt 5208 6561 5208 6561 coupon296 0 1 rfl rfl k

theorem cell_834_2187 : ∀ k, Options (834+2187*k) :=
  split (r:=834) (m:=2187) cell_834_6561 cell_3021_6561 cell_5208_6561

theorem cell_1563_2187 (k : ℕ) : Options (1563+2187*k) := @signedAt 1563 2187 1563 2187 105 729 coupon297 coupon292 0 1 2 3 rfl rfl rfl rfl k

theorem cell_105_729 : ∀ k, Options (105+729*k) :=
  split (r:=105) (m:=729) cell_105_2187 cell_834_2187 cell_1563_2187

theorem cell_348_2187 (k : ℕ) : Options (348+2187*k) := @signedAt 348 2187 348 2187 348 2187 coupon298 coupon299 0 1 0 1 rfl rfl rfl rfl k

theorem cell_1077_2187 (k : ℕ) : Options (1077+2187*k) := @signedAt 1077 2187 1077 2187 1077 2187 coupon300 coupon301 0 1 0 1 rfl rfl rfl rfl k

theorem cell_1806_2187 (k : ℕ) : Options (1806+2187*k) := @directAt 1806 2187 1806 2187 coupon302 0 1 rfl rfl k

theorem cell_348_729 : ∀ k, Options (348+729*k) :=
  split (r:=348) (m:=729) cell_348_2187 cell_1077_2187 cell_1806_2187

theorem cell_591_2187 (k : ℕ) : Options (591+2187*k) := @directAt 591 2187 591 2187 coupon303 0 1 rfl rfl k

theorem cell_1320_2187 (k : ℕ) : Options (1320+2187*k) := @directAt 1320 2187 1320 2187 coupon304 0 1 rfl rfl k

theorem cell_2049_6561 (k : ℕ) : Options (2049+6561*k) := @directAt 2049 6561 2049 6561 coupon306 0 1 rfl rfl k

theorem cell_4236_6561 (k : ℕ) : Options (4236+6561*k) := @signedAt 4236 6561 4236 6561 2049 2187 coupon307 coupon305 0 1 1 3 rfl rfl rfl rfl k

theorem cell_6423_6561 (k : ℕ) : Options (6423+6561*k) := @directAt 6423 6561 6423 6561 coupon308 0 1 rfl rfl k

theorem cell_2049_2187 : ∀ k, Options (2049+2187*k) :=
  split (r:=2049) (m:=2187) cell_2049_6561 cell_4236_6561 cell_6423_6561

theorem cell_591_729 : ∀ k, Options (591+729*k) :=
  split (r:=591) (m:=729) cell_591_2187 cell_1320_2187 cell_2049_2187

theorem cell_105_243 : ∀ k, Options (105+243*k) :=
  split (r:=105) (m:=243) cell_105_729 cell_348_729 cell_591_729

theorem cell_186_2187 (k : ℕ) : Options (186+2187*k) := @directAt 186 2187 186 2187 coupon309 0 1 rfl rfl k

theorem cell_915_6561 (k : ℕ) : Options (915+6561*k) := @directAt 915 6561 915 6561 coupon311 0 1 rfl rfl k

theorem cell_3102_6561 (k : ℕ) : Options (3102+6561*k) := @signedAt 3102 6561 915 2187 3102 6561 coupon310 coupon312 1 3 0 1 rfl rfl rfl rfl k

theorem cell_5289_6561 (k : ℕ) : Options (5289+6561*k) := @signedAt 5289 6561 915 2187 5289 6561 coupon310 coupon313 2 3 0 1 rfl rfl rfl rfl k

theorem cell_915_2187 : ∀ k, Options (915+2187*k) :=
  split (r:=915) (m:=2187) cell_915_6561 cell_3102_6561 cell_5289_6561

theorem cell_1644_6561 (k : ℕ) : Options (1644+6561*k) := @directAt 1644 6561 1644 6561 coupon314 0 1 rfl rfl k

theorem cell_3831_6561 (k : ℕ) : Options (3831+6561*k) := @signedAt 3831 6561 3831 6561 3831 6561 coupon315 coupon316 0 1 0 1 rfl rfl rfl rfl k

theorem cell_6018_6561 (k : ℕ) : Options (6018+6561*k) := @signedAt 6018 6561 6018 6561 6018 6561 coupon317 coupon318 0 1 0 1 rfl rfl rfl rfl k

theorem cell_1644_2187 : ∀ k, Options (1644+2187*k) :=
  split (r:=1644) (m:=2187) cell_1644_6561 cell_3831_6561 cell_6018_6561

theorem cell_186_729 : ∀ k, Options (186+729*k) :=
  split (r:=186) (m:=729) cell_186_2187 cell_915_2187 cell_1644_2187

theorem cell_429_19683 (k : ℕ) : Options (429+19683*k) := @directAt 429 19683 429 19683 coupon320 0 1 rfl rfl k

theorem cell_6990_19683 (k : ℕ) : Options (6990+19683*k) := @signedAt 6990 19683 6990 19683 429 729 coupon321 coupon319 0 1 9 27 rfl rfl rfl rfl k

theorem cell_13551_19683 (k : ℕ) : Options (13551+19683*k) := @signedAt 13551 19683 13551 19683 429 729 coupon322 coupon319 0 1 18 27 rfl rfl rfl rfl k

theorem cell_429_6561 : ∀ k, Options (429+6561*k) :=
  split (r:=429) (m:=6561) cell_429_19683 cell_6990_19683 cell_13551_19683

theorem cell_2616_19683 (k : ℕ) : Options (2616+19683*k) := @directAt 2616 19683 2616 19683 coupon323 0 1 rfl rfl k

theorem cell_9177_19683 (k : ℕ) : Options (9177+19683*k) := @directAt 9177 19683 9177 19683 coupon324 0 1 rfl rfl k

theorem cell_15738_19683 (k : ℕ) : Options (15738+19683*k) := @directAt 15738 19683 15738 19683 coupon325 0 1 rfl rfl k

theorem cell_2616_6561 : ∀ k, Options (2616+6561*k) :=
  split (r:=2616) (m:=6561) cell_2616_19683 cell_9177_19683 cell_15738_19683

theorem cell_4803_6561 (k : ℕ) : Options (4803+6561*k) := @directAt 4803 6561 4803 6561 coupon326 0 1 rfl rfl k

theorem cell_429_2187 : ∀ k, Options (429+2187*k) :=
  split (r:=429) (m:=2187) cell_429_6561 cell_2616_6561 cell_4803_6561

theorem cell_1158_2187 (k : ℕ) : Options (1158+2187*k) := @signedAt 1158 2187 1158 2187 429 729 coupon327 coupon319 0 1 1 3 rfl rfl rfl rfl k

theorem cell_1887_2187 (k : ℕ) : Options (1887+2187*k) := @directAt 1887 2187 1887 2187 coupon328 0 1 rfl rfl k

theorem cell_429_729 : ∀ k, Options (429+729*k) :=
  split (r:=429) (m:=729) cell_429_2187 cell_1158_2187 cell_1887_2187

theorem cell_672_6561 (k : ℕ) : Options (672+6561*k) := @directAt 672 6561 672 6561 coupon330 0 1 rfl rfl k

theorem cell_2859_6561 (k : ℕ) : Options (2859+6561*k) := @directAt 2859 6561 2859 6561 coupon331 0 1 rfl rfl k

theorem cell_5046_6561 (k : ℕ) : Options (5046+6561*k) := @directAt 5046 6561 5046 6561 coupon332 0 1 rfl rfl k

theorem cell_672_2187 : ∀ k, Options (672+2187*k) :=
  split (r:=672) (m:=2187) cell_672_6561 cell_2859_6561 cell_5046_6561

theorem cell_1401_2187 (k : ℕ) : Options (1401+2187*k) := @signedAt 1401 2187 1401 2187 672 729 coupon333 coupon329 0 1 1 3 rfl rfl rfl rfl k

theorem cell_2130_2187 (k : ℕ) : Options (2130+2187*k) := @signedAt 2130 2187 2130 2187 672 729 coupon334 coupon329 0 1 2 3 rfl rfl rfl rfl k

theorem cell_672_729 : ∀ k, Options (672+729*k) :=
  split (r:=672) (m:=729) cell_672_2187 cell_1401_2187 cell_2130_2187

theorem cell_186_243 : ∀ k, Options (186+243*k) :=
  split (r:=186) (m:=243) cell_186_729 cell_429_729 cell_672_729

theorem cell_24_81 : ∀ k, Options (24+81*k) :=
  split (r:=24) (m:=81) cell_24_243 cell_105_243 cell_186_243

theorem cell_51_2187 (k : ℕ) : Options (51+2187*k) := @directAt 51 2187 51 2187 coupon335 0 1 rfl rfl k

theorem cell_780_2187 (k : ℕ) : Options (780+2187*k) := @directAt 780 2187 780 2187 coupon336 0 1 rfl rfl k

theorem cell_1509_2187 (k : ℕ) : Options (1509+2187*k) := @directAt 1509 2187 1509 2187 coupon337 0 1 rfl rfl k

theorem cell_51_729 : ∀ k, Options (51+729*k) :=
  split (r:=51) (m:=729) cell_51_2187 cell_780_2187 cell_1509_2187

theorem cell_294_6561 (k : ℕ) : Options (294+6561*k) := @directAt 294 6561 294 6561 coupon338 0 1 rfl rfl k

theorem cell_2481_6561 (k : ℕ) : Options (2481+6561*k) := @directAt 2481 6561 2481 6561 coupon339 0 1 rfl rfl k

theorem cell_4668_6561 (k : ℕ) : Options (4668+6561*k) := @directAt 4668 6561 4668 6561 coupon340 0 1 rfl rfl k

theorem cell_294_2187 : ∀ k, Options (294+2187*k) :=
  split (r:=294) (m:=2187) cell_294_6561 cell_2481_6561 cell_4668_6561

theorem cell_1023_2187 (k : ℕ) : Options (1023+2187*k) := @directAt 1023 2187 1023 2187 coupon341 0 1 rfl rfl k

theorem cell_1752_2187 (k : ℕ) : Options (1752+2187*k) := @directAt 1752 2187 1752 2187 coupon342 0 1 rfl rfl k

theorem cell_294_729 : ∀ k, Options (294+729*k) :=
  split (r:=294) (m:=729) cell_294_2187 cell_1023_2187 cell_1752_2187

theorem cell_537_729 (k : ℕ) : Options (537+729*k) := @directAt 537 729 537 729 coupon343 0 1 rfl rfl k

theorem cell_51_243 : ∀ k, Options (51+243*k) :=
  split (r:=51) (m:=243) cell_51_729 cell_294_729 cell_537_729

theorem cell_132_243 (k : ℕ) : Options (132+243*k) := @directAt 132 243 132 243 coupon344 0 1 rfl rfl k

theorem cell_213_2187 (k : ℕ) : Options (213+2187*k) := @directAt 213 2187 213 2187 coupon346 0 1 rfl rfl k

theorem cell_942_6561 (k : ℕ) : Options (942+6561*k) := @signedAt 942 6561 942 6561 213 729 coupon347 coupon345 0 1 1 9 rfl rfl rfl rfl k

theorem cell_3129_6561 (k : ℕ) : Options (3129+6561*k) := @directAt 3129 6561 3129 6561 coupon348 0 1 rfl rfl k

theorem cell_5316_6561 (k : ℕ) : Options (5316+6561*k) := @signedAt 5316 6561 5316 6561 213 729 coupon349 coupon345 0 1 7 9 rfl rfl rfl rfl k

theorem cell_942_2187 : ∀ k, Options (942+2187*k) :=
  split (r:=942) (m:=2187) cell_942_6561 cell_3129_6561 cell_5316_6561

theorem cell_1671_6561 (k : ℕ) : Options (1671+6561*k) := @directAt 1671 6561 1671 6561 coupon350 0 1 rfl rfl k

theorem cell_3858_6561 (k : ℕ) : Options (3858+6561*k) := @directAt 3858 6561 3858 6561 coupon351 0 1 rfl rfl k

theorem cell_6045_19683 (k : ℕ) : Options (6045+19683*k) := @directAt 6045 19683 6045 19683 coupon352 0 1 rfl rfl k

theorem cell_12606_19683 (k : ℕ) : Options (12606+19683*k) := @directAt 12606 19683 12606 19683 coupon353 0 1 rfl rfl k

theorem cell_19167_19683 (k : ℕ) : Options (19167+19683*k) := @directAt 19167 19683 19167 19683 coupon354 0 1 rfl rfl k

theorem cell_6045_6561 : ∀ k, Options (6045+6561*k) :=
  split (r:=6045) (m:=6561) cell_6045_19683 cell_12606_19683 cell_19167_19683

theorem cell_1671_2187 : ∀ k, Options (1671+2187*k) :=
  split (r:=1671) (m:=2187) cell_1671_6561 cell_3858_6561 cell_6045_6561

theorem cell_213_729 : ∀ k, Options (213+729*k) :=
  split (r:=213) (m:=729) cell_213_2187 cell_942_2187 cell_1671_2187

theorem cell_456_729 (k : ℕ) : Options (456+729*k) := @directAt 456 729 456 729 coupon355 0 1 rfl rfl k

theorem cell_699_729 (k : ℕ) : Options (699+729*k) := @directAt 699 729 699 729 coupon356 0 1 rfl rfl k

theorem cell_213_243 : ∀ k, Options (213+243*k) :=
  split (r:=213) (m:=243) cell_213_729 cell_456_729 cell_699_729

theorem cell_51_81 : ∀ k, Options (51+81*k) :=
  split (r:=51) (m:=81) cell_51_243 cell_132_243 cell_213_243

theorem cell_78_81 (k : ℕ) : Options (78+81*k) := @directAt 78 81 78 81 coupon357 0 1 rfl rfl k

theorem cell_24_27 : ∀ k, Options (24+27*k) :=
  split (r:=24) (m:=27) cell_24_81 cell_51_81 cell_78_81

end CollatzConjecture.Row314Exact62Coupons
