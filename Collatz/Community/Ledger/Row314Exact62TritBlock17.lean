import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants38
import Collatz.Community.Ledger.Row314Exact62Grants39
import Collatz.Community.Ledger.Row314Exact62Grants40
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_17_729 (k : ℕ) : Options (17+729*k) := @directAt 17 729 17 729 coupon1530 0 1 rfl rfl k

theorem cell_260_729 (k : ℕ) : Options (260+729*k) := @directAt 260 729 260 729 coupon1531 0 1 rfl rfl k

theorem cell_503_729 (k : ℕ) : Options (503+729*k) := @directAt 503 729 503 729 coupon1532 0 1 rfl rfl k

theorem cell_17_243 : ∀ k, Options (17+243*k) :=
  split (r:=17) (m:=243) cell_17_729 cell_260_729 cell_503_729

theorem cell_98_729 (k : ℕ) : Options (98+729*k) := @directAt 98 729 98 729 coupon1533 0 1 rfl rfl k

theorem cell_341_729 (k : ℕ) : Options (341+729*k) := @directAt 341 729 341 729 coupon1534 0 1 rfl rfl k

theorem cell_584_2187 (k : ℕ) : Options (584+2187*k) := @directAt 584 2187 584 2187 coupon1535 0 1 rfl rfl k

theorem cell_1313_2187 (k : ℕ) : Options (1313+2187*k) := @directAt 1313 2187 1313 2187 coupon1536 0 1 rfl rfl k

theorem cell_2042_2187 (k : ℕ) : Options (2042+2187*k) := @directAt 2042 2187 2042 2187 coupon1537 0 1 rfl rfl k

theorem cell_584_729 : ∀ k, Options (584+729*k) :=
  split (r:=584) (m:=729) cell_584_2187 cell_1313_2187 cell_2042_2187

theorem cell_98_243 : ∀ k, Options (98+243*k) :=
  split (r:=98) (m:=243) cell_98_729 cell_341_729 cell_584_729

theorem cell_179_243 (k : ℕ) : Options (179+243*k) := @directAt 179 243 179 243 coupon1538 0 1 rfl rfl k

theorem cell_17_81 : ∀ k, Options (17+81*k) :=
  split (r:=17) (m:=81) cell_17_243 cell_98_243 cell_179_243

theorem cell_44_729 (k : ℕ) : Options (44+729*k) := @directAt 44 729 44 729 coupon1539 0 1 rfl rfl k

theorem cell_287_2187 (k : ℕ) : Options (287+2187*k) := @directAt 287 2187 287 2187 coupon1540 0 1 rfl rfl k

theorem cell_1016_2187 (k : ℕ) : Options (1016+2187*k) := @directAt 1016 2187 1016 2187 coupon1541 0 1 rfl rfl k

theorem cell_1745_2187 (k : ℕ) : Options (1745+2187*k) := @directAt 1745 2187 1745 2187 coupon1542 0 1 rfl rfl k

theorem cell_287_729 : ∀ k, Options (287+729*k) :=
  split (r:=287) (m:=729) cell_287_2187 cell_1016_2187 cell_1745_2187

theorem cell_530_729 (k : ℕ) : Options (530+729*k) := @directAt 530 729 530 729 coupon1543 0 1 rfl rfl k

theorem cell_44_243 : ∀ k, Options (44+243*k) :=
  split (r:=44) (m:=243) cell_44_729 cell_287_729 cell_530_729

theorem cell_125_243 (k : ℕ) : Options (125+243*k) := @directAt 125 243 125 243 coupon1544 0 1 rfl rfl k

theorem cell_206_2187 (k : ℕ) : Options (206+2187*k) := @directAt 206 2187 206 2187 coupon1546 0 1 rfl rfl k

theorem cell_935_19683 (k : ℕ) : Options (935+19683*k) := @directAt 935 19683 935 19683 coupon1547 0 1 rfl rfl k

theorem cell_7496_19683 (k : ℕ) : Options (7496+19683*k) := @directAt 7496 19683 7496 19683 coupon1548 0 1 rfl rfl k

theorem cell_14057_19683 (k : ℕ) : Options (14057+19683*k) := @directAt 14057 19683 14057 19683 coupon1549 0 1 rfl rfl k

theorem cell_935_6561 : ∀ k, Options (935+6561*k) :=
  split (r:=935) (m:=6561) cell_935_19683 cell_7496_19683 cell_14057_19683

theorem cell_3122_19683 (k : ℕ) : Options (3122+19683*k) := @directAt 3122 19683 3122 19683 coupon1550 0 1 rfl rfl k

theorem cell_9683_19683 (k : ℕ) : Options (9683+19683*k) := @directAt 9683 19683 9683 19683 coupon1551 0 1 rfl rfl k

theorem cell_16244_19683 (k : ℕ) : Options (16244+19683*k) := @directAt 16244 19683 16244 19683 coupon1552 0 1 rfl rfl k

theorem cell_3122_6561 : ∀ k, Options (3122+6561*k) :=
  split (r:=3122) (m:=6561) cell_3122_19683 cell_9683_19683 cell_16244_19683

theorem cell_5309_6561 (k : ℕ) : Options (5309+6561*k) := @directAt 5309 6561 5309 6561 coupon1553 0 1 rfl rfl k

theorem cell_935_2187 : ∀ k, Options (935+2187*k) :=
  split (r:=935) (m:=2187) cell_935_6561 cell_3122_6561 cell_5309_6561

theorem cell_1664_19683 (k : ℕ) : Options (1664+19683*k) := @directAt 1664 19683 1664 19683 coupon1554 0 1 rfl rfl k

theorem cell_8225_19683 (k : ℕ) : Options (8225+19683*k) := @directAt 8225 19683 8225 19683 coupon1555 0 1 rfl rfl k

theorem cell_14786_19683 (k : ℕ) : Options (14786+19683*k) := @signedAt 14786 19683 14786 19683 206 729 coupon1556 coupon1545 0 1 20 27 rfl rfl rfl rfl k

theorem cell_1664_6561 : ∀ k, Options (1664+6561*k) :=
  split (r:=1664) (m:=6561) cell_1664_19683 cell_8225_19683 cell_14786_19683

theorem cell_3851_6561 (k : ℕ) : Options (3851+6561*k) := @directAt 3851 6561 3851 6561 coupon1557 0 1 rfl rfl k

theorem cell_6038_6561 (k : ℕ) : Options (6038+6561*k) := @signedAt 6038 6561 6038 6561 206 729 coupon1558 coupon1545 0 1 8 9 rfl rfl rfl rfl k

theorem cell_1664_2187 : ∀ k, Options (1664+2187*k) :=
  split (r:=1664) (m:=2187) cell_1664_6561 cell_3851_6561 cell_6038_6561

theorem cell_206_729 : ∀ k, Options (206+729*k) :=
  split (r:=206) (m:=729) cell_206_2187 cell_935_2187 cell_1664_2187

theorem cell_449_729 (k : ℕ) : Options (449+729*k) := @directAt 449 729 449 729 coupon1559 0 1 rfl rfl k

theorem cell_692_2187 (k : ℕ) : Options (692+2187*k) := @directAt 692 2187 692 2187 coupon1560 0 1 rfl rfl k

theorem cell_1421_2187 (k : ℕ) : Options (1421+2187*k) := @directAt 1421 2187 1421 2187 coupon1561 0 1 rfl rfl k

theorem cell_2150_2187 (k : ℕ) : Options (2150+2187*k) := @directAt 2150 2187 2150 2187 coupon1562 0 1 rfl rfl k

theorem cell_692_729 : ∀ k, Options (692+729*k) :=
  split (r:=692) (m:=729) cell_692_2187 cell_1421_2187 cell_2150_2187

theorem cell_206_243 : ∀ k, Options (206+243*k) :=
  split (r:=206) (m:=243) cell_206_729 cell_449_729 cell_692_729

theorem cell_44_81 : ∀ k, Options (44+81*k) :=
  split (r:=44) (m:=81) cell_44_243 cell_125_243 cell_206_243

theorem cell_71_729 (k : ℕ) : Options (71+729*k) := @directAt 71 729 71 729 coupon1564 0 1 rfl rfl k

theorem cell_314_19683 (k : ℕ) : Options (314+19683*k) := @directAt 314 19683 314 19683 coupon1565 0 1 rfl rfl k

theorem cell_6875_59049 (k : ℕ) : Options (6875+59049*k) := @signedAt 6875 59049 6875 59049 71 81 coupon1566 coupon1563 0 1 84 729 rfl rfl rfl rfl k

theorem cell_26558_59049 (k : ℕ) : Options (26558+59049*k) := @directAt 26558 59049 26558 59049 coupon1567 0 1 rfl rfl k

theorem cell_46241_59049 (k : ℕ) : Options (46241+59049*k) := @signedAt 46241 59049 46241 59049 71 81 coupon1568 coupon1563 0 1 570 729 rfl rfl rfl rfl k

theorem cell_6875_19683 : ∀ k, Options (6875+19683*k) :=
  split (r:=6875) (m:=19683) cell_6875_59049 cell_26558_59049 cell_46241_59049

theorem cell_13436_19683 (k : ℕ) : Options (13436+19683*k) := @directAt 13436 19683 13436 19683 coupon1569 0 1 rfl rfl k

theorem cell_314_6561 : ∀ k, Options (314+6561*k) :=
  split (r:=314) (m:=6561) cell_314_19683 cell_6875_19683 cell_13436_19683

theorem cell_2501_6561 (k : ℕ) : Options (2501+6561*k) := @signedAt 2501 6561 2501 6561 71 81 coupon1570 coupon1563 0 1 30 81 rfl rfl rfl rfl k

theorem cell_4688_6561 (k : ℕ) : Options (4688+6561*k) := @directAt 4688 6561 4688 6561 coupon1571 0 1 rfl rfl k

theorem cell_314_2187 : ∀ k, Options (314+2187*k) :=
  split (r:=314) (m:=2187) cell_314_6561 cell_2501_6561 cell_4688_6561

theorem cell_1043_2187 (k : ℕ) : Options (1043+2187*k) := @directAt 1043 2187 1043 2187 coupon1572 0 1 rfl rfl k

theorem cell_1772_2187 (k : ℕ) : Options (1772+2187*k) := @directAt 1772 2187 1772 2187 coupon1573 0 1 rfl rfl k

theorem cell_314_729 : ∀ k, Options (314+729*k) :=
  split (r:=314) (m:=729) cell_314_2187 cell_1043_2187 cell_1772_2187

theorem cell_557_2187 (k : ℕ) : Options (557+2187*k) := @directAt 557 2187 557 2187 coupon1574 0 1 rfl rfl k

theorem cell_1286_6561 (k : ℕ) : Options (1286+6561*k) := @directAt 1286 6561 1286 6561 coupon1575 0 1 rfl rfl k

theorem cell_3473_19683 (k : ℕ) : Options (3473+19683*k) := @signedAt 3473 19683 3473 19683 71 81 coupon1576 coupon1563 0 1 42 243 rfl rfl rfl rfl k

theorem cell_10034_19683 (k : ℕ) : Options (10034+19683*k) := @signedAt 10034 19683 10034 19683 71 81 coupon1577 coupon1563 0 1 123 243 rfl rfl rfl rfl k

theorem cell_16595_19683 (k : ℕ) : Options (16595+19683*k) := @directAt 16595 19683 16595 19683 coupon1578 0 1 rfl rfl k

theorem cell_3473_6561 : ∀ k, Options (3473+6561*k) :=
  split (r:=3473) (m:=6561) cell_3473_19683 cell_10034_19683 cell_16595_19683

theorem cell_5660_6561 (k : ℕ) : Options (5660+6561*k) := @directAt 5660 6561 5660 6561 coupon1579 0 1 rfl rfl k

theorem cell_1286_2187 : ∀ k, Options (1286+2187*k) :=
  split (r:=1286) (m:=2187) cell_1286_6561 cell_3473_6561 cell_5660_6561

theorem cell_2015_2187 (k : ℕ) : Options (2015+2187*k) := @directAt 2015 2187 2015 2187 coupon1580 0 1 rfl rfl k

theorem cell_557_729 : ∀ k, Options (557+729*k) :=
  split (r:=557) (m:=729) cell_557_2187 cell_1286_2187 cell_2015_2187

theorem cell_71_243 : ∀ k, Options (71+243*k) :=
  split (r:=71) (m:=243) cell_71_729 cell_314_729 cell_557_729

theorem cell_152_19683 (k : ℕ) : Options (152+19683*k) := @signedAt 152 19683 152 19683 71 81 coupon1581 coupon1563 0 1 1 243 rfl rfl rfl rfl k

theorem cell_6713_59049 (k : ℕ) : Options (6713+59049*k) := @directAt 6713 59049 6713 59049 coupon1582 0 1 rfl rfl k

theorem cell_26396_59049 (k : ℕ) : Options (26396+59049*k) := @directAt 26396 59049 26396 59049 coupon1583 0 1 rfl rfl k

theorem cell_46079_59049 (k : ℕ) : Options (46079+59049*k) := @directAt 46079 59049 46079 59049 coupon1584 0 1 rfl rfl k

theorem cell_6713_19683 : ∀ k, Options (6713+19683*k) :=
  split (r:=6713) (m:=19683) cell_6713_59049 cell_26396_59049 cell_46079_59049

theorem cell_13274_19683 (k : ℕ) : Options (13274+19683*k) := @directAt 13274 19683 13274 19683 coupon1585 0 1 rfl rfl k

theorem cell_152_6561 : ∀ k, Options (152+6561*k) :=
  split (r:=152) (m:=6561) cell_152_19683 cell_6713_19683 cell_13274_19683

theorem cell_2339_6561 (k : ℕ) : Options (2339+6561*k) := @directAt 2339 6561 2339 6561 coupon1586 0 1 rfl rfl k

theorem cell_4526_6561 (k : ℕ) : Options (4526+6561*k) := @directAt 4526 6561 4526 6561 coupon1587 0 1 rfl rfl k

theorem cell_152_2187 : ∀ k, Options (152+2187*k) :=
  split (r:=152) (m:=2187) cell_152_6561 cell_2339_6561 cell_4526_6561

theorem cell_881_6561 (k : ℕ) : Options (881+6561*k) := @directAt 881 6561 881 6561 coupon1588 0 1 rfl rfl k

theorem cell_3068_6561 (k : ℕ) : Options (3068+6561*k) := @directAt 3068 6561 3068 6561 coupon1589 0 1 rfl rfl k

theorem cell_5255_19683 (k : ℕ) : Options (5255+19683*k) := @directAt 5255 19683 5255 19683 coupon1590 0 1 rfl rfl k

theorem cell_11816_19683 (k : ℕ) : Options (11816+19683*k) := @signedAt 11816 19683 11816 19683 71 81 coupon1591 coupon1563 0 1 145 243 rfl rfl rfl rfl k

theorem cell_18377_19683 (k : ℕ) : Options (18377+19683*k) := @directAt 18377 19683 18377 19683 coupon1592 0 1 rfl rfl k

theorem cell_5255_6561 : ∀ k, Options (5255+6561*k) :=
  split (r:=5255) (m:=6561) cell_5255_19683 cell_11816_19683 cell_18377_19683

theorem cell_881_2187 : ∀ k, Options (881+2187*k) :=
  split (r:=881) (m:=2187) cell_881_6561 cell_3068_6561 cell_5255_6561

theorem cell_1610_6561 (k : ℕ) : Options (1610+6561*k) := @signedAt 1610 6561 1610 6561 71 81 coupon1593 coupon1563 0 1 19 81 rfl rfl rfl rfl k

theorem cell_3797_6561 (k : ℕ) : Options (3797+6561*k) := @directAt 3797 6561 3797 6561 coupon1594 0 1 rfl rfl k

theorem cell_5984_6561 (k : ℕ) : Options (5984+6561*k) := @directAt 5984 6561 5984 6561 coupon1595 0 1 rfl rfl k

theorem cell_1610_2187 : ∀ k, Options (1610+2187*k) :=
  split (r:=1610) (m:=2187) cell_1610_6561 cell_3797_6561 cell_5984_6561

theorem cell_152_729 : ∀ k, Options (152+729*k) :=
  split (r:=152) (m:=729) cell_152_2187 cell_881_2187 cell_1610_2187

theorem cell_395_729 (k : ℕ) : Options (395+729*k) := @directAt 395 729 395 729 coupon1596 0 1 rfl rfl k

theorem cell_638_729 (k : ℕ) : Options (638+729*k) := @directAt 638 729 638 729 coupon1597 0 1 rfl rfl k

theorem cell_152_243 : ∀ k, Options (152+243*k) :=
  split (r:=152) (m:=243) cell_152_729 cell_395_729 cell_638_729

theorem cell_233_2187 (k : ℕ) : Options (233+2187*k) := @directAt 233 2187 233 2187 coupon1598 0 1 rfl rfl k

theorem cell_962_2187 (k : ℕ) : Options (962+2187*k) := @directAt 962 2187 962 2187 coupon1599 0 1 rfl rfl k

theorem cell_1691_2187 (k : ℕ) : Options (1691+2187*k) := @directAt 1691 2187 1691 2187 coupon1600 0 1 rfl rfl k

theorem cell_233_729 : ∀ k, Options (233+729*k) :=
  split (r:=233) (m:=729) cell_233_2187 cell_962_2187 cell_1691_2187

theorem cell_476_2187 (k : ℕ) : Options (476+2187*k) := @directAt 476 2187 476 2187 coupon1601 0 1 rfl rfl k

theorem cell_1205_6561 (k : ℕ) : Options (1205+6561*k) := @directAt 1205 6561 1205 6561 coupon1602 0 1 rfl rfl k

theorem cell_3392_6561 (k : ℕ) : Options (3392+6561*k) := @signedAt 3392 6561 3392 6561 71 81 coupon1603 coupon1563 0 1 41 81 rfl rfl rfl rfl k

theorem cell_5579_19683 (k : ℕ) : Options (5579+19683*k) := @directAt 5579 19683 5579 19683 coupon1604 0 1 rfl rfl k

theorem cell_12140_19683 (k : ℕ) : Options (12140+19683*k) := @directAt 12140 19683 12140 19683 coupon1605 0 1 rfl rfl k

theorem cell_18701_19683 (k : ℕ) : Options (18701+19683*k) := @signedAt 18701 19683 18701 19683 71 81 coupon1606 coupon1563 0 1 230 243 rfl rfl rfl rfl k

theorem cell_5579_6561 : ∀ k, Options (5579+6561*k) :=
  split (r:=5579) (m:=6561) cell_5579_19683 cell_12140_19683 cell_18701_19683

theorem cell_1205_2187 : ∀ k, Options (1205+2187*k) :=
  split (r:=1205) (m:=2187) cell_1205_6561 cell_3392_6561 cell_5579_6561

theorem cell_1934_6561 (k : ℕ) : Options (1934+6561*k) := @signedAt 1934 6561 1934 6561 71 81 coupon1607 coupon1563 0 1 23 81 rfl rfl rfl rfl k

theorem cell_4121_6561 (k : ℕ) : Options (4121+6561*k) := @directAt 4121 6561 4121 6561 coupon1608 0 1 rfl rfl k

theorem cell_6308_19683 (k : ℕ) : Options (6308+19683*k) := @signedAt 6308 19683 6308 19683 71 81 coupon1609 coupon1563 0 1 77 243 rfl rfl rfl rfl k

theorem cell_12869_19683 (k : ℕ) : Options (12869+19683*k) := @signedAt 12869 19683 12869 19683 71 81 coupon1610 coupon1563 0 1 158 243 rfl rfl rfl rfl k

theorem cell_19430_19683 (k : ℕ) : Options (19430+19683*k) := @directAt 19430 19683 19430 19683 coupon1611 0 1 rfl rfl k

theorem cell_6308_6561 : ∀ k, Options (6308+6561*k) :=
  split (r:=6308) (m:=6561) cell_6308_19683 cell_12869_19683 cell_19430_19683

theorem cell_1934_2187 : ∀ k, Options (1934+2187*k) :=
  split (r:=1934) (m:=2187) cell_1934_6561 cell_4121_6561 cell_6308_6561

theorem cell_476_729 : ∀ k, Options (476+729*k) :=
  split (r:=476) (m:=729) cell_476_2187 cell_1205_2187 cell_1934_2187

theorem cell_719_2187 (k : ℕ) : Options (719+2187*k) := @directAt 719 2187 719 2187 coupon1612 0 1 rfl rfl k

theorem cell_1448_2187 (k : ℕ) : Options (1448+2187*k) := @directAt 1448 2187 1448 2187 coupon1613 0 1 rfl rfl k

theorem cell_2177_19683 (k : ℕ) : Options (2177+19683*k) := @directAt 2177 19683 2177 19683 coupon1614 0 1 rfl rfl k

theorem cell_8738_19683 (k : ℕ) : Options (8738+19683*k) := @directAt 8738 19683 8738 19683 coupon1615 0 1 rfl rfl k

theorem cell_15299_19683 (k : ℕ) : Options (15299+19683*k) := @directAt 15299 19683 15299 19683 coupon1616 0 1 rfl rfl k

theorem cell_2177_6561 : ∀ k, Options (2177+6561*k) :=
  split (r:=2177) (m:=6561) cell_2177_19683 cell_8738_19683 cell_15299_19683

theorem cell_4364_19683 (k : ℕ) : Options (4364+19683*k) := @signedAt 4364 19683 4364 19683 71 81 coupon1617 coupon1563 0 1 53 243 rfl rfl rfl rfl k

theorem cell_10925_19683 (k : ℕ) : Options (10925+19683*k) := @signedAt 10925 19683 10925 19683 71 81 coupon1618 coupon1563 0 1 134 243 rfl rfl rfl rfl k

theorem cell_17486_19683 (k : ℕ) : Options (17486+19683*k) := @signedAt 17486 19683 17486 19683 71 81 coupon1619 coupon1563 0 1 215 243 rfl rfl rfl rfl k

theorem cell_4364_6561 : ∀ k, Options (4364+6561*k) :=
  split (r:=4364) (m:=6561) cell_4364_19683 cell_10925_19683 cell_17486_19683

theorem cell_6551_6561 (k : ℕ) : Options (6551+6561*k) := @directAt 6551 6561 6551 6561 coupon1620 0 1 rfl rfl k

theorem cell_2177_2187 : ∀ k, Options (2177+2187*k) :=
  split (r:=2177) (m:=2187) cell_2177_6561 cell_4364_6561 cell_6551_6561

theorem cell_719_729 : ∀ k, Options (719+729*k) :=
  split (r:=719) (m:=729) cell_719_2187 cell_1448_2187 cell_2177_2187

theorem cell_233_243 : ∀ k, Options (233+243*k) :=
  split (r:=233) (m:=243) cell_233_729 cell_476_729 cell_719_729

theorem cell_71_81 : ∀ k, Options (71+81*k) :=
  split (r:=71) (m:=81) cell_71_243 cell_152_243 cell_233_243

theorem cell_17_27 : ∀ k, Options (17+27*k) :=
  split (r:=17) (m:=27) cell_17_81 cell_44_81 cell_71_81

end CollatzConjecture.Row314Exact62Coupons
