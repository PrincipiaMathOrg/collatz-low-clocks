import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants36
import Collatz.Community.Ledger.Row314Exact62Grants37
import Collatz.Community.Ledger.Row314Exact62Grants38
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_8_81 (k : ℕ) : Options (8+81*k) := @directAt 8 81 8 81 coupon1452 0 1 rfl rfl k

theorem cell_35_243 (k : ℕ) : Options (35+243*k) := @directAt 35 243 35 243 coupon1453 0 1 rfl rfl k

theorem cell_116_2187 (k : ℕ) : Options (116+2187*k) := @directAt 116 2187 116 2187 coupon1454 0 1 rfl rfl k

theorem cell_845_6561 (k : ℕ) : Options (845+6561*k) := @signedAt 845 6561 845 6561 845 2187 coupon1456 coupon1455 0 1 0 3 rfl rfl rfl rfl k

theorem cell_3032_6561 (k : ℕ) : Options (3032+6561*k) := @directAt 3032 6561 3032 6561 coupon1457 0 1 rfl rfl k

theorem cell_5219_19683 (k : ℕ) : Options (5219+19683*k) := @directAt 5219 19683 5219 19683 coupon1458 0 1 rfl rfl k

theorem cell_11780_19683 (k : ℕ) : Options (11780+19683*k) := @signedAt 11780 19683 11780 19683 845 2187 coupon1459 coupon1455 0 1 5 9 rfl rfl rfl rfl k

theorem cell_18341_19683 (k : ℕ) : Options (18341+19683*k) := @directAt 18341 19683 18341 19683 coupon1460 0 1 rfl rfl k

theorem cell_5219_6561 : ∀ k, Options (5219+6561*k) :=
  split (r:=5219) (m:=6561) cell_5219_19683 cell_11780_19683 cell_18341_19683

theorem cell_845_2187 : ∀ k, Options (845+2187*k) :=
  split (r:=845) (m:=2187) cell_845_6561 cell_3032_6561 cell_5219_6561

theorem cell_1574_2187 (k : ℕ) : Options (1574+2187*k) := @signedAt 1574 2187 1574 2187 1574 2187 coupon1461 coupon1462 0 1 0 1 rfl rfl rfl rfl k

theorem cell_116_729 : ∀ k, Options (116+729*k) :=
  split (r:=116) (m:=729) cell_116_2187 cell_845_2187 cell_1574_2187

theorem cell_359_2187 (k : ℕ) : Options (359+2187*k) := @signedAt 359 2187 359 2187 359 729 coupon1464 coupon1463 0 1 0 3 rfl rfl rfl rfl k

theorem cell_1088_6561 (k : ℕ) : Options (1088+6561*k) := @directAt 1088 6561 1088 6561 coupon1465 0 1 rfl rfl k

theorem cell_3275_6561 (k : ℕ) : Options (3275+6561*k) := @signedAt 3275 6561 3275 6561 359 729 coupon1466 coupon1463 0 1 4 9 rfl rfl rfl rfl k

theorem cell_5462_6561 (k : ℕ) : Options (5462+6561*k) := @directAt 5462 6561 5462 6561 coupon1467 0 1 rfl rfl k

theorem cell_1088_2187 : ∀ k, Options (1088+2187*k) :=
  split (r:=1088) (m:=2187) cell_1088_6561 cell_3275_6561 cell_5462_6561

theorem cell_1817_2187 (k : ℕ) : Options (1817+2187*k) := @directAt 1817 2187 1817 2187 coupon1468 0 1 rfl rfl k

theorem cell_359_729 : ∀ k, Options (359+729*k) :=
  split (r:=359) (m:=729) cell_359_2187 cell_1088_2187 cell_1817_2187

theorem cell_602_729 (k : ℕ) : Options (602+729*k) := @signedAt 602 729 602 729 602 729 coupon1469 coupon1470 0 1 0 1 rfl rfl rfl rfl k

theorem cell_116_243 : ∀ k, Options (116+243*k) :=
  split (r:=116) (m:=243) cell_116_729 cell_359_729 cell_602_729

theorem cell_197_729 (k : ℕ) : Options (197+729*k) := @directAt 197 729 197 729 coupon1471 0 1 rfl rfl k

theorem cell_440_19683 (k : ℕ) : Options (440+19683*k) := @directAt 440 19683 440 19683 coupon1472 0 1 rfl rfl k

theorem cell_7001_19683 (k : ℕ) : Options (7001+19683*k) := @directAt 7001 19683 7001 19683 coupon1473 0 1 rfl rfl k

theorem cell_13562_59049 (k : ℕ) : Options (13562+59049*k) := @directAt 13562 59049 13562 59049 coupon1474 0 1 rfl rfl k

theorem cell_33245_59049 (k : ℕ) : Options (33245+59049*k) := @directAt 33245 59049 33245 59049 coupon1475 0 1 rfl rfl k

theorem cell_52928_59049 (k : ℕ) : Options (52928+59049*k) := @directAt 52928 59049 52928 59049 coupon1476 0 1 rfl rfl k

theorem cell_13562_19683 : ∀ k, Options (13562+19683*k) :=
  split (r:=13562) (m:=19683) cell_13562_59049 cell_33245_59049 cell_52928_59049

theorem cell_440_6561 : ∀ k, Options (440+6561*k) :=
  split (r:=440) (m:=6561) cell_440_19683 cell_7001_19683 cell_13562_19683

theorem cell_2627_6561 (k : ℕ) : Options (2627+6561*k) := @directAt 2627 6561 2627 6561 coupon1477 0 1 rfl rfl k

theorem cell_4814_6561 (k : ℕ) : Options (4814+6561*k) := @directAt 4814 6561 4814 6561 coupon1478 0 1 rfl rfl k

theorem cell_440_2187 : ∀ k, Options (440+2187*k) :=
  split (r:=440) (m:=2187) cell_440_6561 cell_2627_6561 cell_4814_6561

theorem cell_1169_6561 (k : ℕ) : Options (1169+6561*k) := @signedAt 1169 6561 1169 6561 1169 2187 coupon1480 coupon1479 0 1 0 3 rfl rfl rfl rfl k

theorem cell_3356_6561 (k : ℕ) : Options (3356+6561*k) := @directAt 3356 6561 3356 6561 coupon1481 0 1 rfl rfl k

theorem cell_5543_6561 (k : ℕ) : Options (5543+6561*k) := @directAt 5543 6561 5543 6561 coupon1482 0 1 rfl rfl k

theorem cell_1169_2187 : ∀ k, Options (1169+2187*k) :=
  split (r:=1169) (m:=2187) cell_1169_6561 cell_3356_6561 cell_5543_6561

theorem cell_1898_2187 (k : ℕ) : Options (1898+2187*k) := @directAt 1898 2187 1898 2187 coupon1483 0 1 rfl rfl k

theorem cell_440_729 : ∀ k, Options (440+729*k) :=
  split (r:=440) (m:=729) cell_440_2187 cell_1169_2187 cell_1898_2187

theorem cell_683_2187 (k : ℕ) : Options (683+2187*k) := @signedAt 683 2187 683 729 683 2187 coupon1484 coupon1485 0 3 0 1 rfl rfl rfl rfl k

theorem cell_1412_2187 (k : ℕ) : Options (1412+2187*k) := @directAt 1412 2187 1412 2187 coupon1486 0 1 rfl rfl k

theorem cell_2141_6561 (k : ℕ) : Options (2141+6561*k) := @directAt 2141 6561 2141 6561 coupon1487 0 1 rfl rfl k

theorem cell_4328_6561 (k : ℕ) : Options (4328+6561*k) := @directAt 4328 6561 4328 6561 coupon1488 0 1 rfl rfl k

theorem cell_6515_6561 (k : ℕ) : Options (6515+6561*k) := @directAt 6515 6561 6515 6561 coupon1489 0 1 rfl rfl k

theorem cell_2141_2187 : ∀ k, Options (2141+2187*k) :=
  split (r:=2141) (m:=2187) cell_2141_6561 cell_4328_6561 cell_6515_6561

theorem cell_683_729 : ∀ k, Options (683+729*k) :=
  split (r:=683) (m:=729) cell_683_2187 cell_1412_2187 cell_2141_2187

theorem cell_197_243 : ∀ k, Options (197+243*k) :=
  split (r:=197) (m:=243) cell_197_729 cell_440_729 cell_683_729

theorem cell_35_81 : ∀ k, Options (35+81*k) :=
  split (r:=35) (m:=81) cell_35_243 cell_116_243 cell_197_243

theorem cell_62_729 (k : ℕ) : Options (62+729*k) := @directAt 62 729 62 729 coupon1491 0 1 rfl rfl k

theorem cell_305_729 (k : ℕ) : Options (305+729*k) := @signedAt 305 729 305 729 62 81 coupon1492 coupon1490 0 1 3 9 rfl rfl rfl rfl k

theorem cell_548_729 (k : ℕ) : Options (548+729*k) := @directAt 548 729 548 729 coupon1493 0 1 rfl rfl k

theorem cell_62_243 : ∀ k, Options (62+243*k) :=
  split (r:=62) (m:=243) cell_62_729 cell_305_729 cell_548_729

theorem cell_143_6561 (k : ℕ) : Options (143+6561*k) := @directAt 143 6561 143 6561 coupon1494 0 1 rfl rfl k

theorem cell_2330_6561 (k : ℕ) : Options (2330+6561*k) := @directAt 2330 6561 2330 6561 coupon1495 0 1 rfl rfl k

theorem cell_4517_6561 (k : ℕ) : Options (4517+6561*k) := @directAt 4517 6561 4517 6561 coupon1496 0 1 rfl rfl k

theorem cell_143_2187 : ∀ k, Options (143+2187*k) :=
  split (r:=143) (m:=2187) cell_143_6561 cell_2330_6561 cell_4517_6561

theorem cell_872_6561 (k : ℕ) : Options (872+6561*k) := @directAt 872 6561 872 6561 coupon1497 0 1 rfl rfl k

theorem cell_3059_19683 (k : ℕ) : Options (3059+19683*k) := @directAt 3059 19683 3059 19683 coupon1498 0 1 rfl rfl k

theorem cell_9620_19683 (k : ℕ) : Options (9620+19683*k) := @directAt 9620 19683 9620 19683 coupon1499 0 1 rfl rfl k

theorem cell_16181_19683 (k : ℕ) : Options (16181+19683*k) := @directAt 16181 19683 16181 19683 coupon1500 0 1 rfl rfl k

theorem cell_3059_6561 : ∀ k, Options (3059+6561*k) :=
  split (r:=3059) (m:=6561) cell_3059_19683 cell_9620_19683 cell_16181_19683

theorem cell_5246_6561 (k : ℕ) : Options (5246+6561*k) := @signedAt 5246 6561 5246 6561 62 81 coupon1501 coupon1490 0 1 64 81 rfl rfl rfl rfl k

theorem cell_872_2187 : ∀ k, Options (872+2187*k) :=
  split (r:=872) (m:=2187) cell_872_6561 cell_3059_6561 cell_5246_6561

theorem cell_1601_2187 (k : ℕ) : Options (1601+2187*k) := @directAt 1601 2187 1601 2187 coupon1502 0 1 rfl rfl k

theorem cell_143_729 : ∀ k, Options (143+729*k) :=
  split (r:=143) (m:=729) cell_143_2187 cell_872_2187 cell_1601_2187

theorem cell_386_6561 (k : ℕ) : Options (386+6561*k) := @directAt 386 6561 386 6561 coupon1503 0 1 rfl rfl k

theorem cell_2573_6561 (k : ℕ) : Options (2573+6561*k) := @directAt 2573 6561 2573 6561 coupon1504 0 1 rfl rfl k

theorem cell_4760_6561 (k : ℕ) : Options (4760+6561*k) := @signedAt 4760 6561 4760 6561 62 81 coupon1505 coupon1490 0 1 58 81 rfl rfl rfl rfl k

theorem cell_386_2187 : ∀ k, Options (386+2187*k) :=
  split (r:=386) (m:=2187) cell_386_6561 cell_2573_6561 cell_4760_6561

theorem cell_1115_6561 (k : ℕ) : Options (1115+6561*k) := @directAt 1115 6561 1115 6561 coupon1506 0 1 rfl rfl k

theorem cell_3302_6561 (k : ℕ) : Options (3302+6561*k) := @signedAt 3302 6561 3302 6561 62 81 coupon1507 coupon1490 0 1 40 81 rfl rfl rfl rfl k

theorem cell_5489_6561 (k : ℕ) : Options (5489+6561*k) := @directAt 5489 6561 5489 6561 coupon1508 0 1 rfl rfl k

theorem cell_1115_2187 : ∀ k, Options (1115+2187*k) :=
  split (r:=1115) (m:=2187) cell_1115_6561 cell_3302_6561 cell_5489_6561

theorem cell_1844_6561 (k : ℕ) : Options (1844+6561*k) := @directAt 1844 6561 1844 6561 coupon1509 0 1 rfl rfl k

theorem cell_4031_19683 (k : ℕ) : Options (4031+19683*k) := @directAt 4031 19683 4031 19683 coupon1510 0 1 rfl rfl k

theorem cell_10592_19683 (k : ℕ) : Options (10592+19683*k) := @signedAt 10592 19683 10592 19683 62 81 coupon1511 coupon1490 0 1 130 243 rfl rfl rfl rfl k

theorem cell_17153_19683 (k : ℕ) : Options (17153+19683*k) := @signedAt 17153 19683 17153 19683 62 81 coupon1512 coupon1490 0 1 211 243 rfl rfl rfl rfl k

theorem cell_4031_6561 : ∀ k, Options (4031+6561*k) :=
  split (r:=4031) (m:=6561) cell_4031_19683 cell_10592_19683 cell_17153_19683

theorem cell_6218_6561 (k : ℕ) : Options (6218+6561*k) := @signedAt 6218 6561 6218 6561 62 81 coupon1513 coupon1490 0 1 76 81 rfl rfl rfl rfl k

theorem cell_1844_2187 : ∀ k, Options (1844+2187*k) :=
  split (r:=1844) (m:=2187) cell_1844_6561 cell_4031_6561 cell_6218_6561

theorem cell_386_729 : ∀ k, Options (386+729*k) :=
  split (r:=386) (m:=729) cell_386_2187 cell_1115_2187 cell_1844_2187

theorem cell_629_6561 (k : ℕ) : Options (629+6561*k) := @directAt 629 6561 629 6561 coupon1514 0 1 rfl rfl k

theorem cell_2816_6561 (k : ℕ) : Options (2816+6561*k) := @signedAt 2816 6561 2816 6561 62 81 coupon1515 coupon1490 0 1 34 81 rfl rfl rfl rfl k

theorem cell_5003_19683 (k : ℕ) : Options (5003+19683*k) := @directAt 5003 19683 5003 19683 coupon1516 0 1 rfl rfl k

theorem cell_11564_19683 (k : ℕ) : Options (11564+19683*k) := @directAt 11564 19683 11564 19683 coupon1517 0 1 rfl rfl k

theorem cell_18125_19683 (k : ℕ) : Options (18125+19683*k) := @directAt 18125 19683 18125 19683 coupon1518 0 1 rfl rfl k

theorem cell_5003_6561 : ∀ k, Options (5003+6561*k) :=
  split (r:=5003) (m:=6561) cell_5003_19683 cell_11564_19683 cell_18125_19683

theorem cell_629_2187 : ∀ k, Options (629+2187*k) :=
  split (r:=629) (m:=2187) cell_629_6561 cell_2816_6561 cell_5003_6561

theorem cell_1358_2187 (k : ℕ) : Options (1358+2187*k) := @directAt 1358 2187 1358 2187 coupon1519 0 1 rfl rfl k

theorem cell_2087_6561 (k : ℕ) : Options (2087+6561*k) := @directAt 2087 6561 2087 6561 coupon1520 0 1 rfl rfl k

theorem cell_4274_6561 (k : ℕ) : Options (4274+6561*k) := @directAt 4274 6561 4274 6561 coupon1521 0 1 rfl rfl k

theorem cell_6461_6561 (k : ℕ) : Options (6461+6561*k) := @directAt 6461 6561 6461 6561 coupon1522 0 1 rfl rfl k

theorem cell_2087_2187 : ∀ k, Options (2087+2187*k) :=
  split (r:=2087) (m:=2187) cell_2087_6561 cell_4274_6561 cell_6461_6561

theorem cell_629_729 : ∀ k, Options (629+729*k) :=
  split (r:=629) (m:=729) cell_629_2187 cell_1358_2187 cell_2087_2187

theorem cell_143_243 : ∀ k, Options (143+243*k) :=
  split (r:=143) (m:=243) cell_143_729 cell_386_729 cell_629_729

theorem cell_224_729 (k : ℕ) : Options (224+729*k) := @directAt 224 729 224 729 coupon1523 0 1 rfl rfl k

theorem cell_467_2187 (k : ℕ) : Options (467+2187*k) := @directAt 467 2187 467 2187 coupon1524 0 1 rfl rfl k

theorem cell_1196_2187 (k : ℕ) : Options (1196+2187*k) := @directAt 1196 2187 1196 2187 coupon1525 0 1 rfl rfl k

theorem cell_1925_6561 (k : ℕ) : Options (1925+6561*k) := @directAt 1925 6561 1925 6561 coupon1526 0 1 rfl rfl k

theorem cell_4112_6561 (k : ℕ) : Options (4112+6561*k) := @directAt 4112 6561 4112 6561 coupon1527 0 1 rfl rfl k

theorem cell_6299_6561 (k : ℕ) : Options (6299+6561*k) := @directAt 6299 6561 6299 6561 coupon1528 0 1 rfl rfl k

theorem cell_1925_2187 : ∀ k, Options (1925+2187*k) :=
  split (r:=1925) (m:=2187) cell_1925_6561 cell_4112_6561 cell_6299_6561

theorem cell_467_729 : ∀ k, Options (467+729*k) :=
  split (r:=467) (m:=729) cell_467_2187 cell_1196_2187 cell_1925_2187

theorem cell_710_729 (k : ℕ) : Options (710+729*k) := @signedAt 710 729 710 729 62 81 coupon1529 coupon1490 0 1 8 9 rfl rfl rfl rfl k

theorem cell_224_243 : ∀ k, Options (224+243*k) :=
  split (r:=224) (m:=243) cell_224_729 cell_467_729 cell_710_729

theorem cell_62_81 : ∀ k, Options (62+81*k) :=
  split (r:=62) (m:=81) cell_62_243 cell_143_243 cell_224_243

theorem cell_8_27 : ∀ k, Options (8+27*k) :=
  split (r:=8) (m:=27) cell_8_81 cell_35_81 cell_62_81

end CollatzConjecture.Row314Exact62Coupons
