import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants34
import Collatz.Community.Ledger.Row314Exact62Grants35
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_5_243 (k : ℕ) : Options (5+243*k) := @directAt 5 243 5 243 coupon1375 0 1 rfl rfl k

theorem cell_86_2187 (k : ℕ) : Options (86+2187*k) := @directAt 86 2187 86 2187 coupon1376 0 1 rfl rfl k

theorem cell_815_19683 (k : ℕ) : Options (815+19683*k) := @signedAt 815 19683 815 19683 5 9 coupon1377 coupon1374 0 1 90 2187 rfl rfl rfl rfl k

theorem cell_7376_19683 (k : ℕ) : Options (7376+19683*k) := @directAt 7376 19683 7376 19683 coupon1378 0 1 rfl rfl k

theorem cell_13937_19683 (k : ℕ) : Options (13937+19683*k) := @directAt 13937 19683 13937 19683 coupon1379 0 1 rfl rfl k

theorem cell_815_6561 : ∀ k, Options (815+6561*k) :=
  split (r:=815) (m:=6561) cell_815_19683 cell_7376_19683 cell_13937_19683

theorem cell_3002_6561 (k : ℕ) : Options (3002+6561*k) := @directAt 3002 6561 3002 6561 coupon1380 0 1 rfl rfl k

theorem cell_5189_6561 (k : ℕ) : Options (5189+6561*k) := @directAt 5189 6561 5189 6561 coupon1381 0 1 rfl rfl k

theorem cell_815_2187 : ∀ k, Options (815+2187*k) :=
  split (r:=815) (m:=2187) cell_815_6561 cell_3002_6561 cell_5189_6561

theorem cell_1544_19683 (k : ℕ) : Options (1544+19683*k) := @directAt 1544 19683 1544 19683 coupon1382 0 1 rfl rfl k

theorem cell_8105_19683 (k : ℕ) : Options (8105+19683*k) := @directAt 8105 19683 8105 19683 coupon1383 0 1 rfl rfl k

theorem cell_14666_19683 (k : ℕ) : Options (14666+19683*k) := @directAt 14666 19683 14666 19683 coupon1384 0 1 rfl rfl k

theorem cell_1544_6561 : ∀ k, Options (1544+6561*k) :=
  split (r:=1544) (m:=6561) cell_1544_19683 cell_8105_19683 cell_14666_19683

theorem cell_3731_6561 (k : ℕ) : Options (3731+6561*k) := @signedAt 3731 6561 3731 6561 5 9 coupon1385 coupon1374 0 1 414 729 rfl rfl rfl rfl k

theorem cell_5918_6561 (k : ℕ) : Options (5918+6561*k) := @signedAt 5918 6561 5918 6561 5 9 coupon1386 coupon1374 0 1 657 729 rfl rfl rfl rfl k

theorem cell_1544_2187 : ∀ k, Options (1544+2187*k) :=
  split (r:=1544) (m:=2187) cell_1544_6561 cell_3731_6561 cell_5918_6561

theorem cell_86_729 : ∀ k, Options (86+729*k) :=
  split (r:=86) (m:=729) cell_86_2187 cell_815_2187 cell_1544_2187

theorem cell_329_2187 (k : ℕ) : Options (329+2187*k) := @directAt 329 2187 329 2187 coupon1387 0 1 rfl rfl k

theorem cell_1058_2187 (k : ℕ) : Options (1058+2187*k) := @directAt 1058 2187 1058 2187 coupon1388 0 1 rfl rfl k

theorem cell_1787_6561 (k : ℕ) : Options (1787+6561*k) := @directAt 1787 6561 1787 6561 coupon1389 0 1 rfl rfl k

theorem cell_3974_6561 (k : ℕ) : Options (3974+6561*k) := @directAt 3974 6561 3974 6561 coupon1390 0 1 rfl rfl k

theorem cell_6161_6561 (k : ℕ) : Options (6161+6561*k) := @directAt 6161 6561 6161 6561 coupon1391 0 1 rfl rfl k

theorem cell_1787_2187 : ∀ k, Options (1787+2187*k) :=
  split (r:=1787) (m:=2187) cell_1787_6561 cell_3974_6561 cell_6161_6561

theorem cell_329_729 : ∀ k, Options (329+729*k) :=
  split (r:=329) (m:=729) cell_329_2187 cell_1058_2187 cell_1787_2187

theorem cell_572_2187 (k : ℕ) : Options (572+2187*k) := @signedAt 572 2187 572 2187 5 9 coupon1392 coupon1374 0 1 63 243 rfl rfl rfl rfl k

theorem cell_1301_2187 (k : ℕ) : Options (1301+2187*k) := @directAt 1301 2187 1301 2187 coupon1393 0 1 rfl rfl k

theorem cell_2030_19683 (k : ℕ) : Options (2030+19683*k) := @directAt 2030 19683 2030 19683 coupon1394 0 1 rfl rfl k

theorem cell_8591_19683 (k : ℕ) : Options (8591+19683*k) := @directAt 8591 19683 8591 19683 coupon1395 0 1 rfl rfl k

theorem cell_15152_19683 (k : ℕ) : Options (15152+19683*k) := @directAt 15152 19683 15152 19683 coupon1396 0 1 rfl rfl k

theorem cell_2030_6561 : ∀ k, Options (2030+6561*k) :=
  split (r:=2030) (m:=6561) cell_2030_19683 cell_8591_19683 cell_15152_19683

theorem cell_4217_6561 (k : ℕ) : Options (4217+6561*k) := @directAt 4217 6561 4217 6561 coupon1397 0 1 rfl rfl k

theorem cell_6404_6561 (k : ℕ) : Options (6404+6561*k) := @signedAt 6404 6561 6404 6561 5 9 coupon1398 coupon1374 0 1 711 729 rfl rfl rfl rfl k

theorem cell_2030_2187 : ∀ k, Options (2030+2187*k) :=
  split (r:=2030) (m:=2187) cell_2030_6561 cell_4217_6561 cell_6404_6561

theorem cell_572_729 : ∀ k, Options (572+729*k) :=
  split (r:=572) (m:=729) cell_572_2187 cell_1301_2187 cell_2030_2187

theorem cell_86_243 : ∀ k, Options (86+243*k) :=
  split (r:=86) (m:=243) cell_86_729 cell_329_729 cell_572_729

theorem cell_167_243 (k : ℕ) : Options (167+243*k) := @directAt 167 243 167 243 coupon1399 0 1 rfl rfl k

theorem cell_5_81 : ∀ k, Options (5+81*k) :=
  split (r:=5) (m:=81) cell_5_243 cell_86_243 cell_167_243

theorem cell_32_729 (k : ℕ) : Options (32+729*k) := @directAt 32 729 32 729 coupon1400 0 1 rfl rfl k

theorem cell_275_729 (k : ℕ) : Options (275+729*k) := @signedAt 275 729 275 729 5 9 coupon1401 coupon1374 0 1 30 81 rfl rfl rfl rfl k

theorem cell_518_729 (k : ℕ) : Options (518+729*k) := @directAt 518 729 518 729 coupon1402 0 1 rfl rfl k

theorem cell_32_243 : ∀ k, Options (32+243*k) :=
  split (r:=32) (m:=243) cell_32_729 cell_275_729 cell_518_729

theorem cell_113_243 (k : ℕ) : Options (113+243*k) := @directAt 113 243 113 243 coupon1403 0 1 rfl rfl k

theorem cell_194_729 (k : ℕ) : Options (194+729*k) := @directAt 194 729 194 729 coupon1404 0 1 rfl rfl k

theorem cell_437_729 (k : ℕ) : Options (437+729*k) := @signedAt 437 729 437 729 5 9 coupon1405 coupon1374 0 1 48 81 rfl rfl rfl rfl k

theorem cell_680_2187 (k : ℕ) : Options (680+2187*k) := @directAt 680 2187 680 2187 coupon1406 0 1 rfl rfl k

theorem cell_1409_2187 (k : ℕ) : Options (1409+2187*k) := @directAt 1409 2187 1409 2187 coupon1407 0 1 rfl rfl k

theorem cell_2138_2187 (k : ℕ) : Options (2138+2187*k) := @directAt 2138 2187 2138 2187 coupon1408 0 1 rfl rfl k

theorem cell_680_729 : ∀ k, Options (680+729*k) :=
  split (r:=680) (m:=729) cell_680_2187 cell_1409_2187 cell_2138_2187

theorem cell_194_243 : ∀ k, Options (194+243*k) :=
  split (r:=194) (m:=243) cell_194_729 cell_437_729 cell_680_729

theorem cell_32_81 : ∀ k, Options (32+81*k) :=
  split (r:=32) (m:=81) cell_32_243 cell_113_243 cell_194_243

theorem cell_59_81 (k : ℕ) : Options (59+81*k) := @directAt 59 81 59 81 coupon1409 0 1 rfl rfl k

theorem cell_5_27 : ∀ k, Options (5+27*k) :=
  split (r:=5) (m:=27) cell_5_81 cell_32_81 cell_59_81

end CollatzConjecture.Row314Exact62Coupons
