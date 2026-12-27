import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants34
import Collatz.Community.Ledger.Row314Exact62Grants35
import Collatz.Community.Ledger.Row314Exact62Grants36
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_14_729 (k : ℕ) : Options (14+729*k) := @directAt 14 729 14 729 coupon1410 0 1 rfl rfl k

theorem cell_257_729 (k : ℕ) : Options (257+729*k) := @directAt 257 729 257 729 coupon1411 0 1 rfl rfl k

theorem cell_500_729 (k : ℕ) : Options (500+729*k) := @directAt 500 729 500 729 coupon1412 0 1 rfl rfl k

theorem cell_14_243 : ∀ k, Options (14+243*k) :=
  split (r:=14) (m:=243) cell_14_729 cell_257_729 cell_500_729

theorem cell_95_243 (k : ℕ) : Options (95+243*k) := @directAt 95 243 95 243 coupon1413 0 1 rfl rfl k

theorem cell_176_2187 (k : ℕ) : Options (176+2187*k) := @signedAt 176 2187 176 2187 5 9 coupon1414 coupon1374 0 1 19 243 rfl rfl rfl rfl k

theorem cell_905_2187 (k : ℕ) : Options (905+2187*k) := @directAt 905 2187 905 2187 coupon1415 0 1 rfl rfl k

theorem cell_1634_2187 (k : ℕ) : Options (1634+2187*k) := @directAt 1634 2187 1634 2187 coupon1416 0 1 rfl rfl k

theorem cell_176_729 : ∀ k, Options (176+729*k) :=
  split (r:=176) (m:=729) cell_176_2187 cell_905_2187 cell_1634_2187

theorem cell_419_2187 (k : ℕ) : Options (419+2187*k) := @directAt 419 2187 419 2187 coupon1417 0 1 rfl rfl k

theorem cell_1148_2187 (k : ℕ) : Options (1148+2187*k) := @directAt 1148 2187 1148 2187 coupon1418 0 1 rfl rfl k

theorem cell_1877_2187 (k : ℕ) : Options (1877+2187*k) := @directAt 1877 2187 1877 2187 coupon1419 0 1 rfl rfl k

theorem cell_419_729 : ∀ k, Options (419+729*k) :=
  split (r:=419) (m:=729) cell_419_2187 cell_1148_2187 cell_1877_2187

theorem cell_662_2187 (k : ℕ) : Options (662+2187*k) := @directAt 662 2187 662 2187 coupon1420 0 1 rfl rfl k

theorem cell_1391_2187 (k : ℕ) : Options (1391+2187*k) := @directAt 1391 2187 1391 2187 coupon1421 0 1 rfl rfl k

theorem cell_2120_2187 (k : ℕ) : Options (2120+2187*k) := @directAt 2120 2187 2120 2187 coupon1422 0 1 rfl rfl k

theorem cell_662_729 : ∀ k, Options (662+729*k) :=
  split (r:=662) (m:=729) cell_662_2187 cell_1391_2187 cell_2120_2187

theorem cell_176_243 : ∀ k, Options (176+243*k) :=
  split (r:=176) (m:=243) cell_176_729 cell_419_729 cell_662_729

theorem cell_14_81 : ∀ k, Options (14+81*k) :=
  split (r:=14) (m:=81) cell_14_243 cell_95_243 cell_176_243

theorem cell_41_729 (k : ℕ) : Options (41+729*k) := @signedAt 41 729 41 729 5 9 coupon1423 coupon1374 0 1 4 81 rfl rfl rfl rfl k

theorem cell_284_729 (k : ℕ) : Options (284+729*k) := @signedAt 284 729 284 729 5 9 coupon1424 coupon1374 0 1 31 81 rfl rfl rfl rfl k

theorem cell_527_729 (k : ℕ) : Options (527+729*k) := @directAt 527 729 527 729 coupon1425 0 1 rfl rfl k

theorem cell_41_243 : ∀ k, Options (41+243*k) :=
  split (r:=41) (m:=243) cell_41_729 cell_284_729 cell_527_729

theorem cell_122_243 (k : ℕ) : Options (122+243*k) := @directAt 122 243 122 243 coupon1426 0 1 rfl rfl k

theorem cell_203_243 (k : ℕ) : Options (203+243*k) := @directAt 203 243 203 243 coupon1427 0 1 rfl rfl k

theorem cell_41_81 : ∀ k, Options (41+81*k) :=
  split (r:=41) (m:=81) cell_41_243 cell_122_243 cell_203_243

theorem cell_68_729 (k : ℕ) : Options (68+729*k) := @directAt 68 729 68 729 coupon1428 0 1 rfl rfl k

theorem cell_311_729 (k : ℕ) : Options (311+729*k) := @directAt 311 729 311 729 coupon1429 0 1 rfl rfl k

theorem cell_554_2187 (k : ℕ) : Options (554+2187*k) := @directAt 554 2187 554 2187 coupon1430 0 1 rfl rfl k

theorem cell_1283_19683 (k : ℕ) : Options (1283+19683*k) := @directAt 1283 19683 1283 19683 coupon1431 0 1 rfl rfl k

theorem cell_7844_19683 (k : ℕ) : Options (7844+19683*k) := @directAt 7844 19683 7844 19683 coupon1432 0 1 rfl rfl k

theorem cell_14405_19683 (k : ℕ) : Options (14405+19683*k) := @directAt 14405 19683 14405 19683 coupon1433 0 1 rfl rfl k

theorem cell_1283_6561 : ∀ k, Options (1283+6561*k) :=
  split (r:=1283) (m:=6561) cell_1283_19683 cell_7844_19683 cell_14405_19683

theorem cell_3470_19683 (k : ℕ) : Options (3470+19683*k) := @signedAt 3470 19683 3470 19683 5 9 coupon1434 coupon1374 0 1 385 2187 rfl rfl rfl rfl k

theorem cell_10031_19683 (k : ℕ) : Options (10031+19683*k) := @directAt 10031 19683 10031 19683 coupon1435 0 1 rfl rfl k

theorem cell_16592_19683 (k : ℕ) : Options (16592+19683*k) := @directAt 16592 19683 16592 19683 coupon1436 0 1 rfl rfl k

theorem cell_3470_6561 : ∀ k, Options (3470+6561*k) :=
  split (r:=3470) (m:=6561) cell_3470_19683 cell_10031_19683 cell_16592_19683

theorem cell_5657_6561 (k : ℕ) : Options (5657+6561*k) := @signedAt 5657 6561 5657 6561 5 9 coupon1437 coupon1374 0 1 628 729 rfl rfl rfl rfl k

theorem cell_1283_2187 : ∀ k, Options (1283+2187*k) :=
  split (r:=1283) (m:=2187) cell_1283_6561 cell_3470_6561 cell_5657_6561

theorem cell_2012_2187 (k : ℕ) : Options (2012+2187*k) := @directAt 2012 2187 2012 2187 coupon1438 0 1 rfl rfl k

theorem cell_554_729 : ∀ k, Options (554+729*k) :=
  split (r:=554) (m:=729) cell_554_2187 cell_1283_2187 cell_2012_2187

theorem cell_68_243 : ∀ k, Options (68+243*k) :=
  split (r:=68) (m:=243) cell_68_729 cell_311_729 cell_554_729

theorem cell_149_243 (k : ℕ) : Options (149+243*k) := @directAt 149 243 149 243 coupon1439 0 1 rfl rfl k

theorem cell_230_243 (k : ℕ) : Options (230+243*k) := @directAt 230 243 230 243 coupon1440 0 1 rfl rfl k

theorem cell_68_81 : ∀ k, Options (68+81*k) :=
  split (r:=68) (m:=81) cell_68_243 cell_149_243 cell_230_243

theorem cell_14_27 : ∀ k, Options (14+27*k) :=
  split (r:=14) (m:=27) cell_14_81 cell_41_81 cell_68_81

end CollatzConjecture.Row314Exact62Coupons
