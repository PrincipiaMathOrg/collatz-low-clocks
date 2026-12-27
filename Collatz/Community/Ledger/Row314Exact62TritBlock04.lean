import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants14
import Collatz.Community.Ledger.Row314Exact62Grants15
import Collatz.Community.Ledger.Row314Exact62Grants16
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_4_2187 (k : ℕ) : Options (4+2187*k) := @directAt 4 2187 4 2187 coupon576 0 1 rfl rfl k

theorem cell_733_2187 (k : ℕ) : Options (733+2187*k) := @directAt 733 2187 733 2187 coupon577 0 1 rfl rfl k

theorem cell_1462_2187 (k : ℕ) : Options (1462+2187*k) := @directAt 1462 2187 1462 2187 coupon578 0 1 rfl rfl k

theorem cell_4_729 : ∀ k, Options (4+729*k) :=
  split (r:=4) (m:=729) cell_4_2187 cell_733_2187 cell_1462_2187

theorem cell_247_6561 (k : ℕ) : Options (247+6561*k) := @directAt 247 6561 247 6561 coupon579 0 1 rfl rfl k

theorem cell_2434_19683 (k : ℕ) : Options (2434+19683*k) := @directAt 2434 19683 2434 19683 coupon580 0 1 rfl rfl k

theorem cell_8995_59049 (k : ℕ) : Options (8995+59049*k) := @directAt 8995 59049 8995 59049 coupon581 0 1 rfl rfl k

theorem cell_28678_59049 (k : ℕ) : Options (28678+59049*k) := @directAt 28678 59049 28678 59049 coupon582 0 1 rfl rfl k

theorem cell_48361_59049 (k : ℕ) : Options (48361+59049*k) := @directAt 48361 59049 48361 59049 coupon583 0 1 rfl rfl k

theorem cell_8995_19683 : ∀ k, Options (8995+19683*k) :=
  split (r:=8995) (m:=19683) cell_8995_59049 cell_28678_59049 cell_48361_59049

theorem cell_15556_19683 (k : ℕ) : Options (15556+19683*k) := @directAt 15556 19683 15556 19683 coupon584 0 1 rfl rfl k

theorem cell_2434_6561 : ∀ k, Options (2434+6561*k) :=
  split (r:=2434) (m:=6561) cell_2434_19683 cell_8995_19683 cell_15556_19683

theorem cell_4621_19683 (k : ℕ) : Options (4621+19683*k) := @directAt 4621 19683 4621 19683 coupon585 0 1 rfl rfl k

theorem cell_11182_19683 (k : ℕ) : Options (11182+19683*k) := @signedAt 11182 19683 11182 19683 4 243 coupon586 coupon575 0 1 46 81 rfl rfl rfl rfl k

theorem cell_17743_19683 (k : ℕ) : Options (17743+19683*k) := @directAt 17743 19683 17743 19683 coupon587 0 1 rfl rfl k

theorem cell_4621_6561 : ∀ k, Options (4621+6561*k) :=
  split (r:=4621) (m:=6561) cell_4621_19683 cell_11182_19683 cell_17743_19683

theorem cell_247_2187 : ∀ k, Options (247+2187*k) :=
  split (r:=247) (m:=2187) cell_247_6561 cell_2434_6561 cell_4621_6561

theorem cell_976_2187 (k : ℕ) : Options (976+2187*k) := @signedAt 976 2187 976 2187 4 243 coupon588 coupon575 0 1 4 9 rfl rfl rfl rfl k

theorem cell_1705_2187 (k : ℕ) : Options (1705+2187*k) := @directAt 1705 2187 1705 2187 coupon589 0 1 rfl rfl k

theorem cell_247_729 : ∀ k, Options (247+729*k) :=
  split (r:=247) (m:=729) cell_247_2187 cell_976_2187 cell_1705_2187

theorem cell_490_2187 (k : ℕ) : Options (490+2187*k) := @signedAt 490 2187 490 2187 4 243 coupon590 coupon575 0 1 2 9 rfl rfl rfl rfl k

theorem cell_1219_2187 (k : ℕ) : Options (1219+2187*k) := @directAt 1219 2187 1219 2187 coupon591 0 1 rfl rfl k

theorem cell_1948_2187 (k : ℕ) : Options (1948+2187*k) := @directAt 1948 2187 1948 2187 coupon592 0 1 rfl rfl k

theorem cell_490_729 : ∀ k, Options (490+729*k) :=
  split (r:=490) (m:=729) cell_490_2187 cell_1219_2187 cell_1948_2187

theorem cell_4_243 : ∀ k, Options (4+243*k) :=
  split (r:=4) (m:=243) cell_4_729 cell_247_729 cell_490_729

theorem cell_85_729 (k : ℕ) : Options (85+729*k) := @directAt 85 729 85 729 coupon593 0 1 rfl rfl k

theorem cell_328_729 (k : ℕ) : Options (328+729*k) := @directAt 328 729 328 729 coupon594 0 1 rfl rfl k

theorem cell_571_2187 (k : ℕ) : Options (571+2187*k) := @directAt 571 2187 571 2187 coupon595 0 1 rfl rfl k

theorem cell_1300_2187 (k : ℕ) : Options (1300+2187*k) := @directAt 1300 2187 1300 2187 coupon596 0 1 rfl rfl k

theorem cell_2029_2187 (k : ℕ) : Options (2029+2187*k) := @directAt 2029 2187 2029 2187 coupon597 0 1 rfl rfl k

theorem cell_571_729 : ∀ k, Options (571+729*k) :=
  split (r:=571) (m:=729) cell_571_2187 cell_1300_2187 cell_2029_2187

theorem cell_85_243 : ∀ k, Options (85+243*k) :=
  split (r:=85) (m:=243) cell_85_729 cell_328_729 cell_571_729

theorem cell_166_2187 (k : ℕ) : Options (166+2187*k) := @directAt 166 2187 166 2187 coupon599 0 1 rfl rfl k

theorem cell_895_6561 (k : ℕ) : Options (895+6561*k) := @directAt 895 6561 895 6561 coupon600 0 1 rfl rfl k

theorem cell_3082_6561 (k : ℕ) : Options (3082+6561*k) := @signedAt 3082 6561 3082 6561 166 243 coupon601 coupon598 0 1 12 27 rfl rfl rfl rfl k

theorem cell_5269_6561 (k : ℕ) : Options (5269+6561*k) := @directAt 5269 6561 5269 6561 coupon602 0 1 rfl rfl k

theorem cell_895_2187 : ∀ k, Options (895+2187*k) :=
  split (r:=895) (m:=2187) cell_895_6561 cell_3082_6561 cell_5269_6561

theorem cell_1624_2187 (k : ℕ) : Options (1624+2187*k) := @directAt 1624 2187 1624 2187 coupon603 0 1 rfl rfl k

theorem cell_166_729 : ∀ k, Options (166+729*k) :=
  split (r:=166) (m:=729) cell_166_2187 cell_895_2187 cell_1624_2187

theorem cell_409_729 (k : ℕ) : Options (409+729*k) := @signedAt 409 729 409 729 166 243 coupon604 coupon598 0 1 1 3 rfl rfl rfl rfl k

theorem cell_652_729 (k : ℕ) : Options (652+729*k) := @directAt 652 729 652 729 coupon605 0 1 rfl rfl k

theorem cell_166_243 : ∀ k, Options (166+243*k) :=
  split (r:=166) (m:=243) cell_166_729 cell_409_729 cell_652_729

theorem cell_4_81 : ∀ k, Options (4+81*k) :=
  split (r:=4) (m:=81) cell_4_243 cell_85_243 cell_166_243

theorem cell_31_243 (k : ℕ) : Options (31+243*k) := @directAt 31 243 31 243 coupon606 0 1 rfl rfl k

theorem cell_112_729 (k : ℕ) : Options (112+729*k) := @signedAt 112 729 112 729 112 729 coupon607 coupon608 0 1 0 1 rfl rfl rfl rfl k

theorem cell_355_729 (k : ℕ) : Options (355+729*k) := @directAt 355 729 355 729 coupon609 0 1 rfl rfl k

theorem cell_598_729 (k : ℕ) : Options (598+729*k) := @directAt 598 729 598 729 coupon610 0 1 rfl rfl k

theorem cell_112_243 : ∀ k, Options (112+243*k) :=
  split (r:=112) (m:=243) cell_112_729 cell_355_729 cell_598_729

theorem cell_193_6561 (k : ℕ) : Options (193+6561*k) := @directAt 193 6561 193 6561 coupon612 0 1 rfl rfl k

theorem cell_2380_6561 (k : ℕ) : Options (2380+6561*k) := @signedAt 2380 6561 193 2187 2380 6561 coupon611 coupon613 1 3 0 1 rfl rfl rfl rfl k

theorem cell_4567_6561 (k : ℕ) : Options (4567+6561*k) := @directAt 4567 6561 4567 6561 coupon614 0 1 rfl rfl k

theorem cell_193_2187 : ∀ k, Options (193+2187*k) :=
  split (r:=193) (m:=2187) cell_193_6561 cell_2380_6561 cell_4567_6561

theorem cell_922_2187 (k : ℕ) : Options (922+2187*k) := @directAt 922 2187 922 2187 coupon615 0 1 rfl rfl k

theorem cell_1651_2187 (k : ℕ) : Options (1651+2187*k) := @directAt 1651 2187 1651 2187 coupon616 0 1 rfl rfl k

theorem cell_193_729 : ∀ k, Options (193+729*k) :=
  split (r:=193) (m:=729) cell_193_2187 cell_922_2187 cell_1651_2187

theorem cell_436_2187 (k : ℕ) : Options (436+2187*k) := @directAt 436 2187 436 2187 coupon617 0 1 rfl rfl k

theorem cell_1165_2187 (k : ℕ) : Options (1165+2187*k) := @directAt 1165 2187 1165 2187 coupon618 0 1 rfl rfl k

theorem cell_1894_2187 (k : ℕ) : Options (1894+2187*k) := @directAt 1894 2187 1894 2187 coupon619 0 1 rfl rfl k

theorem cell_436_729 : ∀ k, Options (436+729*k) :=
  split (r:=436) (m:=729) cell_436_2187 cell_1165_2187 cell_1894_2187

theorem cell_679_6561 (k : ℕ) : Options (679+6561*k) := @signedAt 679 6561 679 6561 679 2187 coupon621 coupon620 0 1 0 3 rfl rfl rfl rfl k

theorem cell_2866_6561 (k : ℕ) : Options (2866+6561*k) := @directAt 2866 6561 2866 6561 coupon622 0 1 rfl rfl k

theorem cell_5053_6561 (k : ℕ) : Options (5053+6561*k) := @directAt 5053 6561 5053 6561 coupon623 0 1 rfl rfl k

theorem cell_679_2187 : ∀ k, Options (679+2187*k) :=
  split (r:=679) (m:=2187) cell_679_6561 cell_2866_6561 cell_5053_6561

theorem cell_1408_2187 (k : ℕ) : Options (1408+2187*k) := @directAt 1408 2187 1408 2187 coupon624 0 1 rfl rfl k

theorem cell_2137_6561 (k : ℕ) : Options (2137+6561*k) := @directAt 2137 6561 2137 6561 coupon626 0 1 rfl rfl k

theorem cell_4324_6561 (k : ℕ) : Options (4324+6561*k) := @directAt 4324 6561 4324 6561 coupon627 0 1 rfl rfl k

theorem cell_6511_6561 (k : ℕ) : Options (6511+6561*k) := @signedAt 6511 6561 6511 6561 2137 2187 coupon628 coupon625 0 1 2 3 rfl rfl rfl rfl k

theorem cell_2137_2187 : ∀ k, Options (2137+2187*k) :=
  split (r:=2137) (m:=2187) cell_2137_6561 cell_4324_6561 cell_6511_6561

theorem cell_679_729 : ∀ k, Options (679+729*k) :=
  split (r:=679) (m:=729) cell_679_2187 cell_1408_2187 cell_2137_2187

theorem cell_193_243 : ∀ k, Options (193+243*k) :=
  split (r:=193) (m:=243) cell_193_729 cell_436_729 cell_679_729

theorem cell_31_81 : ∀ k, Options (31+81*k) :=
  split (r:=31) (m:=81) cell_31_243 cell_112_243 cell_193_243

theorem cell_58_729 (k : ℕ) : Options (58+729*k) := @directAt 58 729 58 729 coupon629 0 1 rfl rfl k

theorem cell_301_729 (k : ℕ) : Options (301+729*k) := @directAt 301 729 301 729 coupon630 0 1 rfl rfl k

theorem cell_544_2187 (k : ℕ) : Options (544+2187*k) := @directAt 544 2187 544 2187 coupon631 0 1 rfl rfl k

theorem cell_1273_2187 (k : ℕ) : Options (1273+2187*k) := @directAt 1273 2187 1273 2187 coupon632 0 1 rfl rfl k

theorem cell_2002_6561 (k : ℕ) : Options (2002+6561*k) := @directAt 2002 6561 2002 6561 coupon634 0 1 rfl rfl k

theorem cell_4189_19683 (k : ℕ) : Options (4189+19683*k) := @directAt 4189 19683 4189 19683 coupon635 0 1 rfl rfl k

theorem cell_10750_59049 (k : ℕ) : Options (10750+59049*k) := @directAt 10750 59049 10750 59049 coupon636 0 1 rfl rfl k

theorem cell_30433_59049 (k : ℕ) : Options (30433+59049*k) := @directAt 30433 59049 30433 59049 coupon637 0 1 rfl rfl k

theorem cell_50116_59049 (k : ℕ) : Options (50116+59049*k) := @directAt 50116 59049 50116 59049 coupon638 0 1 rfl rfl k

theorem cell_10750_19683 : ∀ k, Options (10750+19683*k) :=
  split (r:=10750) (m:=19683) cell_10750_59049 cell_30433_59049 cell_50116_59049

theorem cell_17311_19683 (k : ℕ) : Options (17311+19683*k) := @directAt 17311 19683 17311 19683 coupon639 0 1 rfl rfl k

theorem cell_4189_6561 : ∀ k, Options (4189+6561*k) :=
  split (r:=4189) (m:=6561) cell_4189_19683 cell_10750_19683 cell_17311_19683

theorem cell_6376_6561 (k : ℕ) : Options (6376+6561*k) := @signedAt 6376 6561 6376 6561 2002 2187 coupon640 coupon633 0 1 2 3 rfl rfl rfl rfl k

theorem cell_2002_2187 : ∀ k, Options (2002+2187*k) :=
  split (r:=2002) (m:=2187) cell_2002_6561 cell_4189_6561 cell_6376_6561

theorem cell_544_729 : ∀ k, Options (544+729*k) :=
  split (r:=544) (m:=729) cell_544_2187 cell_1273_2187 cell_2002_2187

theorem cell_58_243 : ∀ k, Options (58+243*k) :=
  split (r:=58) (m:=243) cell_58_729 cell_301_729 cell_544_729

theorem cell_139_6561 (k : ℕ) : Options (139+6561*k) := @directAt 139 6561 139 6561 coupon642 0 1 rfl rfl k

theorem cell_2326_19683 (k : ℕ) : Options (2326+19683*k) := @signedAt 2326 19683 139 243 2326 19683 coupon641 coupon643 9 81 0 1 rfl rfl rfl rfl k

theorem cell_8887_19683 (k : ℕ) : Options (8887+19683*k) := @signedAt 8887 19683 139 243 8887 19683 coupon641 coupon644 36 81 0 1 rfl rfl rfl rfl k

theorem cell_15448_59049 (k : ℕ) : Options (15448+59049*k) := @directAt 15448 59049 15448 59049 coupon645 0 1 rfl rfl k

theorem cell_35131_59049 (k : ℕ) : Options (35131+59049*k) := @directAt 35131 59049 35131 59049 coupon646 0 1 rfl rfl k

theorem cell_54814_59049 (k : ℕ) : Options (54814+59049*k) := @directAt 54814 59049 54814 59049 coupon647 0 1 rfl rfl k

theorem cell_15448_19683 : ∀ k, Options (15448+19683*k) :=
  split (r:=15448) (m:=19683) cell_15448_59049 cell_35131_59049 cell_54814_59049

theorem cell_2326_6561 : ∀ k, Options (2326+6561*k) :=
  split (r:=2326) (m:=6561) cell_2326_19683 cell_8887_19683 cell_15448_19683

theorem cell_4513_19683 (k : ℕ) : Options (4513+19683*k) := @directAt 4513 19683 4513 19683 coupon648 0 1 rfl rfl k

theorem cell_11074_19683 (k : ℕ) : Options (11074+19683*k) := @directAt 11074 19683 11074 19683 coupon649 0 1 rfl rfl k

theorem cell_17635_19683 (k : ℕ) : Options (17635+19683*k) := @directAt 17635 19683 17635 19683 coupon650 0 1 rfl rfl k

theorem cell_4513_6561 : ∀ k, Options (4513+6561*k) :=
  split (r:=4513) (m:=6561) cell_4513_19683 cell_11074_19683 cell_17635_19683

theorem cell_139_2187 : ∀ k, Options (139+2187*k) :=
  split (r:=139) (m:=2187) cell_139_6561 cell_2326_6561 cell_4513_6561

theorem cell_868_2187 (k : ℕ) : Options (868+2187*k) := @signedAt 868 2187 139 243 868 2187 coupon641 coupon651 3 9 0 1 rfl rfl rfl rfl k

theorem cell_1597_2187 (k : ℕ) : Options (1597+2187*k) := @signedAt 1597 2187 139 243 1597 2187 coupon641 coupon652 6 9 0 1 rfl rfl rfl rfl k

theorem cell_139_729 : ∀ k, Options (139+729*k) :=
  split (r:=139) (m:=729) cell_139_2187 cell_868_2187 cell_1597_2187

theorem cell_382_6561 (k : ℕ) : Options (382+6561*k) := @directAt 382 6561 382 6561 coupon653 0 1 rfl rfl k

theorem cell_2569_6561 (k : ℕ) : Options (2569+6561*k) := @signedAt 2569 6561 139 243 2569 6561 coupon641 coupon654 10 27 0 1 rfl rfl rfl rfl k

theorem cell_4756_6561 (k : ℕ) : Options (4756+6561*k) := @directAt 4756 6561 4756 6561 coupon655 0 1 rfl rfl k

theorem cell_382_2187 : ∀ k, Options (382+2187*k) :=
  split (r:=382) (m:=2187) cell_382_6561 cell_2569_6561 cell_4756_6561

theorem cell_1111_6561 (k : ℕ) : Options (1111+6561*k) := @directAt 1111 6561 1111 6561 coupon656 0 1 rfl rfl k

theorem cell_3298_6561 (k : ℕ) : Options (3298+6561*k) := @directAt 3298 6561 3298 6561 coupon657 0 1 rfl rfl k

theorem cell_5485_6561 (k : ℕ) : Options (5485+6561*k) := @directAt 5485 6561 5485 6561 coupon658 0 1 rfl rfl k

theorem cell_1111_2187 : ∀ k, Options (1111+2187*k) :=
  split (r:=1111) (m:=2187) cell_1111_6561 cell_3298_6561 cell_5485_6561

theorem cell_1840_2187 (k : ℕ) : Options (1840+2187*k) := @signedAt 1840 2187 139 243 1840 2187 coupon641 coupon659 7 9 0 1 rfl rfl rfl rfl k

theorem cell_382_729 : ∀ k, Options (382+729*k) :=
  split (r:=382) (m:=729) cell_382_2187 cell_1111_2187 cell_1840_2187

theorem cell_625_729 (k : ℕ) : Options (625+729*k) := @signedAt 625 729 139 243 625 729 coupon641 coupon660 2 3 0 1 rfl rfl rfl rfl k

theorem cell_139_243 : ∀ k, Options (139+243*k) :=
  split (r:=139) (m:=243) cell_139_729 cell_382_729 cell_625_729

theorem cell_220_243 (k : ℕ) : Options (220+243*k) := @directAt 220 243 220 243 coupon661 0 1 rfl rfl k

theorem cell_58_81 : ∀ k, Options (58+81*k) :=
  split (r:=58) (m:=81) cell_58_243 cell_139_243 cell_220_243

theorem cell_4_27 : ∀ k, Options (4+27*k) :=
  split (r:=4) (m:=27) cell_4_81 cell_31_81 cell_58_81

end CollatzConjecture.Row314Exact62Coupons
