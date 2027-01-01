import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants40
import Collatz.Community.Ledger.Row314Exact62Grants41
import Collatz.Community.Ledger.Row314Exact62Grants42
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_26_729 (k : ℕ) : Options (26+729*k) := @signedAt 26 729 26 729 26 81 coupon1622 coupon1621 0 1 0 9 rfl rfl rfl rfl k

theorem cell_269_729 (k : ℕ) : Options (269+729*k) := @directAt 269 729 269 729 coupon1623 0 1 rfl rfl k

theorem cell_512_729 (k : ℕ) : Options (512+729*k) := @directAt 512 729 512 729 coupon1624 0 1 rfl rfl k

theorem cell_26_243 : ∀ k, Options (26+243*k) :=
  split (r:=26) (m:=243) cell_26_729 cell_269_729 cell_512_729

theorem cell_107_729 (k : ℕ) : Options (107+729*k) := @signedAt 107 729 107 729 26 81 coupon1625 coupon1621 0 1 1 9 rfl rfl rfl rfl k

theorem cell_350_729 (k : ℕ) : Options (350+729*k) := @directAt 350 729 350 729 coupon1626 0 1 rfl rfl k

theorem cell_593_2187 (k : ℕ) : Options (593+2187*k) := @signedAt 593 2187 593 2187 26 81 coupon1627 coupon1621 0 1 7 27 rfl rfl rfl rfl k

theorem cell_1322_2187 (k : ℕ) : Options (1322+2187*k) := @signedAt 1322 2187 1322 2187 26 81 coupon1628 coupon1621 0 1 16 27 rfl rfl rfl rfl k

theorem cell_2051_2187 (k : ℕ) : Options (2051+2187*k) := @signedAt 2051 2187 2051 2187 26 81 coupon1629 coupon1621 0 1 25 27 rfl rfl rfl rfl k

theorem cell_593_729 : ∀ k, Options (593+729*k) :=
  split (r:=593) (m:=729) cell_593_2187 cell_1322_2187 cell_2051_2187

theorem cell_107_243 : ∀ k, Options (107+243*k) :=
  split (r:=107) (m:=243) cell_107_729 cell_350_729 cell_593_729

theorem cell_188_2187 (k : ℕ) : Options (188+2187*k) := @signedAt 188 2187 188 2187 26 81 coupon1630 coupon1621 0 1 2 27 rfl rfl rfl rfl k

theorem cell_917_6561 (k : ℕ) : Options (917+6561*k) := @signedAt 917 6561 917 6561 26 81 coupon1631 coupon1621 0 1 11 81 rfl rfl rfl rfl k

theorem cell_3104_19683 (k : ℕ) : Options (3104+19683*k) := @directAt 3104 19683 3104 19683 coupon1632 0 1 rfl rfl k

theorem cell_9665_19683 (k : ℕ) : Options (9665+19683*k) := @directAt 9665 19683 9665 19683 coupon1633 0 1 rfl rfl k

theorem cell_16226_19683 (k : ℕ) : Options (16226+19683*k) := @directAt 16226 19683 16226 19683 coupon1634 0 1 rfl rfl k

theorem cell_3104_6561 : ∀ k, Options (3104+6561*k) :=
  split (r:=3104) (m:=6561) cell_3104_19683 cell_9665_19683 cell_16226_19683

theorem cell_5291_19683 (k : ℕ) : Options (5291+19683*k) := @directAt 5291 19683 5291 19683 coupon1635 0 1 rfl rfl k

theorem cell_11852_19683 (k : ℕ) : Options (11852+19683*k) := @directAt 11852 19683 11852 19683 coupon1636 0 1 rfl rfl k

theorem cell_18413_19683 (k : ℕ) : Options (18413+19683*k) := @directAt 18413 19683 18413 19683 coupon1637 0 1 rfl rfl k

theorem cell_5291_6561 : ∀ k, Options (5291+6561*k) :=
  split (r:=5291) (m:=6561) cell_5291_19683 cell_11852_19683 cell_18413_19683

theorem cell_917_2187 : ∀ k, Options (917+2187*k) :=
  split (r:=917) (m:=2187) cell_917_6561 cell_3104_6561 cell_5291_6561

theorem cell_1646_2187 (k : ℕ) : Options (1646+2187*k) := @signedAt 1646 2187 1646 2187 26 81 coupon1638 coupon1621 0 1 20 27 rfl rfl rfl rfl k

theorem cell_188_729 : ∀ k, Options (188+729*k) :=
  split (r:=188) (m:=729) cell_188_2187 cell_917_2187 cell_1646_2187

theorem cell_431_6561 (k : ℕ) : Options (431+6561*k) := @signedAt 431 6561 431 6561 26 81 coupon1639 coupon1621 0 1 5 81 rfl rfl rfl rfl k

theorem cell_2618_6561 (k : ℕ) : Options (2618+6561*k) := @directAt 2618 6561 2618 6561 coupon1640 0 1 rfl rfl k

theorem cell_4805_6561 (k : ℕ) : Options (4805+6561*k) := @directAt 4805 6561 4805 6561 coupon1641 0 1 rfl rfl k

theorem cell_431_2187 : ∀ k, Options (431+2187*k) :=
  split (r:=431) (m:=2187) cell_431_6561 cell_2618_6561 cell_4805_6561

theorem cell_1160_19683 (k : ℕ) : Options (1160+19683*k) := @signedAt 1160 19683 1160 19683 26 81 coupon1642 coupon1621 0 1 14 243 rfl rfl rfl rfl k

theorem cell_7721_19683 (k : ℕ) : Options (7721+19683*k) := @directAt 7721 19683 7721 19683 coupon1643 0 1 rfl rfl k

theorem cell_14282_19683 (k : ℕ) : Options (14282+19683*k) := @signedAt 14282 19683 14282 19683 26 81 coupon1644 coupon1621 0 1 176 243 rfl rfl rfl rfl k

theorem cell_1160_6561 : ∀ k, Options (1160+6561*k) :=
  split (r:=1160) (m:=6561) cell_1160_19683 cell_7721_19683 cell_14282_19683

theorem cell_3347_19683 (k : ℕ) : Options (3347+19683*k) := @directAt 3347 19683 3347 19683 coupon1645 0 1 rfl rfl k

theorem cell_9908_19683 (k : ℕ) : Options (9908+19683*k) := @directAt 9908 19683 9908 19683 coupon1646 0 1 rfl rfl k

theorem cell_16469_19683 (k : ℕ) : Options (16469+19683*k) := @directAt 16469 19683 16469 19683 coupon1647 0 1 rfl rfl k

theorem cell_3347_6561 : ∀ k, Options (3347+6561*k) :=
  split (r:=3347) (m:=6561) cell_3347_19683 cell_9908_19683 cell_16469_19683

theorem cell_5534_19683 (k : ℕ) : Options (5534+19683*k) := @signedAt 5534 19683 5534 19683 26 81 coupon1648 coupon1621 0 1 68 243 rfl rfl rfl rfl k

theorem cell_12095_19683 (k : ℕ) : Options (12095+19683*k) := @directAt 12095 19683 12095 19683 coupon1649 0 1 rfl rfl k

theorem cell_18656_19683 (k : ℕ) : Options (18656+19683*k) := @directAt 18656 19683 18656 19683 coupon1650 0 1 rfl rfl k

theorem cell_5534_6561 : ∀ k, Options (5534+6561*k) :=
  split (r:=5534) (m:=6561) cell_5534_19683 cell_12095_19683 cell_18656_19683

theorem cell_1160_2187 : ∀ k, Options (1160+2187*k) :=
  split (r:=1160) (m:=2187) cell_1160_6561 cell_3347_6561 cell_5534_6561

theorem cell_1889_19683 (k : ℕ) : Options (1889+19683*k) := @directAt 1889 19683 1889 19683 coupon1651 0 1 rfl rfl k

theorem cell_8450_19683 (k : ℕ) : Options (8450+19683*k) := @directAt 8450 19683 8450 19683 coupon1652 0 1 rfl rfl k

theorem cell_15011_19683 (k : ℕ) : Options (15011+19683*k) := @signedAt 15011 19683 15011 19683 26 81 coupon1653 coupon1621 0 1 185 243 rfl rfl rfl rfl k

theorem cell_1889_6561 : ∀ k, Options (1889+6561*k) :=
  split (r:=1889) (m:=6561) cell_1889_19683 cell_8450_19683 cell_15011_19683

theorem cell_4076_6561 (k : ℕ) : Options (4076+6561*k) := @directAt 4076 6561 4076 6561 coupon1654 0 1 rfl rfl k

theorem cell_6263_6561 (k : ℕ) : Options (6263+6561*k) := @directAt 6263 6561 6263 6561 coupon1655 0 1 rfl rfl k

theorem cell_1889_2187 : ∀ k, Options (1889+2187*k) :=
  split (r:=1889) (m:=2187) cell_1889_6561 cell_4076_6561 cell_6263_6561

theorem cell_431_729 : ∀ k, Options (431+729*k) :=
  split (r:=431) (m:=729) cell_431_2187 cell_1160_2187 cell_1889_2187

theorem cell_674_2187 (k : ℕ) : Options (674+2187*k) := @signedAt 674 2187 674 2187 26 81 coupon1656 coupon1621 0 1 8 27 rfl rfl rfl rfl k

theorem cell_1403_2187 (k : ℕ) : Options (1403+2187*k) := @directAt 1403 2187 1403 2187 coupon1657 0 1 rfl rfl k

theorem cell_2132_6561 (k : ℕ) : Options (2132+6561*k) := @directAt 2132 6561 2132 6561 coupon1658 0 1 rfl rfl k

theorem cell_4319_19683 (k : ℕ) : Options (4319+19683*k) := @directAt 4319 19683 4319 19683 coupon1659 0 1 rfl rfl k

theorem cell_10880_19683 (k : ℕ) : Options (10880+19683*k) := @signedAt 10880 19683 10880 19683 26 81 coupon1660 coupon1621 0 1 134 243 rfl rfl rfl rfl k

theorem cell_17441_19683 (k : ℕ) : Options (17441+19683*k) := @signedAt 17441 19683 17441 19683 26 81 coupon1661 coupon1621 0 1 215 243 rfl rfl rfl rfl k

theorem cell_4319_6561 : ∀ k, Options (4319+6561*k) :=
  split (r:=4319) (m:=6561) cell_4319_19683 cell_10880_19683 cell_17441_19683

theorem cell_6506_6561 (k : ℕ) : Options (6506+6561*k) := @directAt 6506 6561 6506 6561 coupon1662 0 1 rfl rfl k

theorem cell_2132_2187 : ∀ k, Options (2132+2187*k) :=
  split (r:=2132) (m:=2187) cell_2132_6561 cell_4319_6561 cell_6506_6561

theorem cell_674_729 : ∀ k, Options (674+729*k) :=
  split (r:=674) (m:=729) cell_674_2187 cell_1403_2187 cell_2132_2187

theorem cell_188_243 : ∀ k, Options (188+243*k) :=
  split (r:=188) (m:=243) cell_188_729 cell_431_729 cell_674_729

theorem cell_26_81 : ∀ k, Options (26+81*k) :=
  split (r:=26) (m:=81) cell_26_243 cell_107_243 cell_188_243

theorem cell_53_243 (k : ℕ) : Options (53+243*k) := @directAt 53 243 53 243 coupon1663 0 1 rfl rfl k

theorem cell_134_2187 (k : ℕ) : Options (134+2187*k) := @directAt 134 2187 134 2187 coupon1665 0 1 rfl rfl k

theorem cell_863_6561 (k : ℕ) : Options (863+6561*k) := @directAt 863 6561 863 6561 coupon1666 0 1 rfl rfl k

theorem cell_3050_6561 (k : ℕ) : Options (3050+6561*k) := @directAt 3050 6561 3050 6561 coupon1667 0 1 rfl rfl k

theorem cell_5237_19683 (k : ℕ) : Options (5237+19683*k) := @directAt 5237 19683 5237 19683 coupon1668 0 1 rfl rfl k

theorem cell_11798_59049 (k : ℕ) : Options (11798+59049*k) := @directAt 11798 59049 11798 59049 coupon1669 0 1 rfl rfl k

theorem cell_31481_59049 (k : ℕ) : Options (31481+59049*k) := @directAt 31481 59049 31481 59049 coupon1670 0 1 rfl rfl k

theorem cell_51164_59049 (k : ℕ) : Options (51164+59049*k) := @directAt 51164 59049 51164 59049 coupon1671 0 1 rfl rfl k

theorem cell_11798_19683 : ∀ k, Options (11798+19683*k) :=
  split (r:=11798) (m:=19683) cell_11798_59049 cell_31481_59049 cell_51164_59049

theorem cell_18359_19683 (k : ℕ) : Options (18359+19683*k) := @signedAt 18359 19683 18359 19683 134 729 coupon1672 coupon1664 0 1 25 27 rfl rfl rfl rfl k

theorem cell_5237_6561 : ∀ k, Options (5237+6561*k) :=
  split (r:=5237) (m:=6561) cell_5237_19683 cell_11798_19683 cell_18359_19683

theorem cell_863_2187 : ∀ k, Options (863+2187*k) :=
  split (r:=863) (m:=2187) cell_863_6561 cell_3050_6561 cell_5237_6561

theorem cell_1592_2187 (k : ℕ) : Options (1592+2187*k) := @directAt 1592 2187 1592 2187 coupon1673 0 1 rfl rfl k

theorem cell_134_729 : ∀ k, Options (134+729*k) :=
  split (r:=134) (m:=729) cell_134_2187 cell_863_2187 cell_1592_2187

theorem cell_377_729 (k : ℕ) : Options (377+729*k) := @directAt 377 729 377 729 coupon1674 0 1 rfl rfl k

theorem cell_620_6561 (k : ℕ) : Options (620+6561*k) := @directAt 620 6561 620 6561 coupon1676 0 1 rfl rfl k

theorem cell_2807_6561 (k : ℕ) : Options (2807+6561*k) := @directAt 2807 6561 2807 6561 coupon1677 0 1 rfl rfl k

theorem cell_4994_6561 (k : ℕ) : Options (4994+6561*k) := @directAt 4994 6561 4994 6561 coupon1678 0 1 rfl rfl k

theorem cell_620_2187 : ∀ k, Options (620+2187*k) :=
  split (r:=620) (m:=2187) cell_620_6561 cell_2807_6561 cell_4994_6561

theorem cell_1349_6561 (k : ℕ) : Options (1349+6561*k) := @signedAt 1349 6561 1349 6561 620 729 coupon1679 coupon1675 0 1 1 9 rfl rfl rfl rfl k

theorem cell_3536_19683 (k : ℕ) : Options (3536+19683*k) := @directAt 3536 19683 3536 19683 coupon1680 0 1 rfl rfl k

theorem cell_10097_19683 (k : ℕ) : Options (10097+19683*k) := @signedAt 10097 19683 10097 19683 620 729 coupon1681 coupon1675 0 1 13 27 rfl rfl rfl rfl k

theorem cell_16658_19683 (k : ℕ) : Options (16658+19683*k) := @directAt 16658 19683 16658 19683 coupon1682 0 1 rfl rfl k

theorem cell_3536_6561 : ∀ k, Options (3536+6561*k) :=
  split (r:=3536) (m:=6561) cell_3536_19683 cell_10097_19683 cell_16658_19683

theorem cell_5723_6561 (k : ℕ) : Options (5723+6561*k) := @directAt 5723 6561 5723 6561 coupon1683 0 1 rfl rfl k

theorem cell_1349_2187 : ∀ k, Options (1349+2187*k) :=
  split (r:=1349) (m:=2187) cell_1349_6561 cell_3536_6561 cell_5723_6561

theorem cell_2078_6561 (k : ℕ) : Options (2078+6561*k) := @directAt 2078 6561 2078 6561 coupon1684 0 1 rfl rfl k

theorem cell_4265_6561 (k : ℕ) : Options (4265+6561*k) := @directAt 4265 6561 4265 6561 coupon1685 0 1 rfl rfl k

theorem cell_6452_6561 (k : ℕ) : Options (6452+6561*k) := @directAt 6452 6561 6452 6561 coupon1686 0 1 rfl rfl k

theorem cell_2078_2187 : ∀ k, Options (2078+2187*k) :=
  split (r:=2078) (m:=2187) cell_2078_6561 cell_4265_6561 cell_6452_6561

theorem cell_620_729 : ∀ k, Options (620+729*k) :=
  split (r:=620) (m:=729) cell_620_2187 cell_1349_2187 cell_2078_2187

theorem cell_134_243 : ∀ k, Options (134+243*k) :=
  split (r:=134) (m:=243) cell_134_729 cell_377_729 cell_620_729

theorem cell_215_243 (k : ℕ) : Options (215+243*k) := @directAt 215 243 215 243 coupon1687 0 1 rfl rfl k

theorem cell_53_81 : ∀ k, Options (53+81*k) :=
  split (r:=53) (m:=81) cell_53_243 cell_134_243 cell_215_243

theorem cell_80_243 (k : ℕ) : Options (80+243*k) := @directAt 80 243 80 243 coupon1688 0 1 rfl rfl k

theorem cell_161_243 (k : ℕ) : Options (161+243*k) := @signedAt 161 243 161 243 161 243 coupon1689 coupon1690 0 1 0 1 rfl rfl rfl rfl k

theorem cell_242_243 (k : ℕ) : Options (242+243*k) := @directAt 242 243 242 243 coupon1691 0 1 rfl rfl k

theorem cell_80_81 : ∀ k, Options (80+81*k) :=
  split (r:=80) (m:=81) cell_80_243 cell_161_243 cell_242_243

theorem cell_26_27 : ∀ k, Options (26+27*k) :=
  split (r:=26) (m:=27) cell_26_81 cell_53_81 cell_80_81

end CollatzConjecture.Row314Exact62Coupons
