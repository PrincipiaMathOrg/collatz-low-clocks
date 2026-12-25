import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants00
import Collatz.Community.Ledger.Row314Exact62Grants01
import Collatz.Community.Ledger.Row314Exact62Grants02
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_9_2187 (k : ℕ) : Options (9+2187*k) := @directAt 9 2187 9 2187 coupon2 0 1 rfl rfl k

theorem cell_738_6561 (k : ℕ) : Options (738+6561*k) := @directAt 738 6561 738 6561 coupon3 0 1 rfl rfl k

theorem cell_2925_6561 (k : ℕ) : Options (2925+6561*k) := @directAt 2925 6561 2925 6561 coupon4 0 1 rfl rfl k

theorem cell_5112_6561 (k : ℕ) : Options (5112+6561*k) := @signedAt 5112 6561 9 27 5112 6561 coupon1 coupon5 189 243 0 1 rfl rfl rfl rfl k

theorem cell_738_2187 : ∀ k, Options (738+2187*k) :=
  split (r:=738) (m:=2187) cell_738_6561 cell_2925_6561 cell_5112_6561

theorem cell_1467_6561 (k : ℕ) : Options (1467+6561*k) := @signedAt 1467 6561 9 27 1467 6561 coupon1 coupon6 54 243 0 1 rfl rfl rfl rfl k

theorem cell_3654_6561 (k : ℕ) : Options (3654+6561*k) := @directAt 3654 6561 3654 6561 coupon7 0 1 rfl rfl k

theorem cell_5841_59049 (k : ℕ) : Options (5841+59049*k) := @directAt 5841 59049 5841 59049 coupon8 0 1 rfl rfl k

theorem cell_25524_59049 (k : ℕ) : Options (25524+59049*k) := @signedAt 25524 59049 9 27 25524 59049 coupon1 coupon9 945 2187 0 1 rfl rfl rfl rfl k

theorem cell_45207_59049 (k : ℕ) : Options (45207+59049*k) := @directAt 45207 59049 45207 59049 coupon10 0 1 rfl rfl k

theorem cell_5841_19683 : ∀ k, Options (5841+19683*k) :=
  split (r:=5841) (m:=19683) cell_5841_59049 cell_25524_59049 cell_45207_59049

theorem cell_12402_59049 (k : ℕ) : Options (12402+59049*k) := @signedAt 12402 59049 9 27 12402 59049 coupon1 coupon11 459 2187 0 1 rfl rfl rfl rfl k

theorem cell_32085_59049 (k : ℕ) : Options (32085+59049*k) := @signedAt 32085 59049 9 27 32085 59049 coupon1 coupon12 1188 2187 0 1 rfl rfl rfl rfl k

theorem cell_51768_59049 (k : ℕ) : Options (51768+59049*k) := @signedAt 51768 59049 9 27 51768 59049 coupon1 coupon13 1917 2187 0 1 rfl rfl rfl rfl k

theorem cell_12402_19683 : ∀ k, Options (12402+19683*k) :=
  split (r:=12402) (m:=19683) cell_12402_59049 cell_32085_59049 cell_51768_59049

theorem cell_18963_19683 (k : ℕ) : Options (18963+19683*k) := @directAt 18963 19683 18963 19683 coupon14 0 1 rfl rfl k

theorem cell_5841_6561 : ∀ k, Options (5841+6561*k) :=
  split (r:=5841) (m:=6561) cell_5841_19683 cell_12402_19683 cell_18963_19683

theorem cell_1467_2187 : ∀ k, Options (1467+2187*k) :=
  split (r:=1467) (m:=2187) cell_1467_6561 cell_3654_6561 cell_5841_6561

theorem cell_9_729 : ∀ k, Options (9+729*k) :=
  split (r:=9) (m:=729) cell_9_2187 cell_738_2187 cell_1467_2187

theorem cell_252_729 (k : ℕ) : Options (252+729*k) := @directAt 252 729 252 729 coupon15 0 1 rfl rfl k

theorem cell_495_729 (k : ℕ) : Options (495+729*k) := @directAt 495 729 495 729 coupon16 0 1 rfl rfl k

theorem cell_9_243 : ∀ k, Options (9+243*k) :=
  split (r:=9) (m:=243) cell_9_729 cell_252_729 cell_495_729

theorem cell_90_2187 (k : ℕ) : Options (90+2187*k) := @directAt 90 2187 90 2187 coupon17 0 1 rfl rfl k

theorem cell_819_2187 (k : ℕ) : Options (819+2187*k) := @directAt 819 2187 819 2187 coupon18 0 1 rfl rfl k

theorem cell_1548_2187 (k : ℕ) : Options (1548+2187*k) := @directAt 1548 2187 1548 2187 coupon19 0 1 rfl rfl k

theorem cell_90_729 : ∀ k, Options (90+729*k) :=
  split (r:=90) (m:=729) cell_90_2187 cell_819_2187 cell_1548_2187

theorem cell_333_6561 (k : ℕ) : Options (333+6561*k) := @directAt 333 6561 333 6561 coupon20 0 1 rfl rfl k

theorem cell_2520_6561 (k : ℕ) : Options (2520+6561*k) := @directAt 2520 6561 2520 6561 coupon21 0 1 rfl rfl k

theorem cell_4707_6561 (k : ℕ) : Options (4707+6561*k) := @directAt 4707 6561 4707 6561 coupon22 0 1 rfl rfl k

theorem cell_333_2187 : ∀ k, Options (333+2187*k) :=
  split (r:=333) (m:=2187) cell_333_6561 cell_2520_6561 cell_4707_6561

theorem cell_1062_19683 (k : ℕ) : Options (1062+19683*k) := @directAt 1062 19683 1062 19683 coupon23 0 1 rfl rfl k

theorem cell_7623_59049 (k : ℕ) : Options (7623+59049*k) := @directAt 7623 59049 7623 59049 coupon24 0 1 rfl rfl k

theorem cell_27306_59049 (k : ℕ) : Options (27306+59049*k) := @directAt 27306 59049 27306 59049 coupon25 0 1 rfl rfl k

theorem cell_46989_59049 (k : ℕ) : Options (46989+59049*k) := @directAt 46989 59049 46989 59049 coupon26 0 1 rfl rfl k

theorem cell_7623_19683 : ∀ k, Options (7623+19683*k) :=
  split (r:=7623) (m:=19683) cell_7623_59049 cell_27306_59049 cell_46989_59049

theorem cell_14184_19683 (k : ℕ) : Options (14184+19683*k) := @directAt 14184 19683 14184 19683 coupon27 0 1 rfl rfl k

theorem cell_1062_6561 : ∀ k, Options (1062+6561*k) :=
  split (r:=1062) (m:=6561) cell_1062_19683 cell_7623_19683 cell_14184_19683

theorem cell_3249_6561 (k : ℕ) : Options (3249+6561*k) := @directAt 3249 6561 3249 6561 coupon28 0 1 rfl rfl k

theorem cell_5436_6561 (k : ℕ) : Options (5436+6561*k) := @directAt 5436 6561 5436 6561 coupon29 0 1 rfl rfl k

theorem cell_1062_2187 : ∀ k, Options (1062+2187*k) :=
  split (r:=1062) (m:=2187) cell_1062_6561 cell_3249_6561 cell_5436_6561

theorem cell_1791_2187 (k : ℕ) : Options (1791+2187*k) := @directAt 1791 2187 1791 2187 coupon30 0 1 rfl rfl k

theorem cell_333_729 : ∀ k, Options (333+729*k) :=
  split (r:=333) (m:=729) cell_333_2187 cell_1062_2187 cell_1791_2187

theorem cell_576_729 (k : ℕ) : Options (576+729*k) := @directAt 576 729 576 729 coupon31 0 1 rfl rfl k

theorem cell_90_243 : ∀ k, Options (90+243*k) :=
  split (r:=90) (m:=243) cell_90_729 cell_333_729 cell_576_729

theorem cell_171_729 (k : ℕ) : Options (171+729*k) := @directAt 171 729 171 729 coupon32 0 1 rfl rfl k

theorem cell_414_2187 (k : ℕ) : Options (414+2187*k) := @signedAt 414 2187 9 27 414 2187 coupon1 coupon33 15 81 0 1 rfl rfl rfl rfl k

theorem cell_1143_2187 (k : ℕ) : Options (1143+2187*k) := @directAt 1143 2187 1143 2187 coupon34 0 1 rfl rfl k

theorem cell_1872_6561 (k : ℕ) : Options (1872+6561*k) := @directAt 1872 6561 1872 6561 coupon35 0 1 rfl rfl k

theorem cell_4059_19683 (k : ℕ) : Options (4059+19683*k) := @directAt 4059 19683 4059 19683 coupon36 0 1 rfl rfl k

theorem cell_10620_19683 (k : ℕ) : Options (10620+19683*k) := @directAt 10620 19683 10620 19683 coupon37 0 1 rfl rfl k

theorem cell_17181_59049 (k : ℕ) : Options (17181+59049*k) := @directAt 17181 59049 17181 59049 coupon38 0 1 rfl rfl k

theorem cell_36864_59049 (k : ℕ) : Options (36864+59049*k) := @directAt 36864 59049 36864 59049 coupon39 0 1 rfl rfl k

theorem cell_56547_59049 (k : ℕ) : Options (56547+59049*k) := @directAt 56547 59049 56547 59049 coupon40 0 1 rfl rfl k

theorem cell_17181_19683 : ∀ k, Options (17181+19683*k) :=
  split (r:=17181) (m:=19683) cell_17181_59049 cell_36864_59049 cell_56547_59049

theorem cell_4059_6561 : ∀ k, Options (4059+6561*k) :=
  split (r:=4059) (m:=6561) cell_4059_19683 cell_10620_19683 cell_17181_19683

theorem cell_6246_6561 (k : ℕ) : Options (6246+6561*k) := @directAt 6246 6561 6246 6561 coupon41 0 1 rfl rfl k

theorem cell_1872_2187 : ∀ k, Options (1872+2187*k) :=
  split (r:=1872) (m:=2187) cell_1872_6561 cell_4059_6561 cell_6246_6561

theorem cell_414_729 : ∀ k, Options (414+729*k) :=
  split (r:=414) (m:=729) cell_414_2187 cell_1143_2187 cell_1872_2187

theorem cell_657_2187 (k : ℕ) : Options (657+2187*k) := @directAt 657 2187 657 2187 coupon42 0 1 rfl rfl k

theorem cell_1386_2187 (k : ℕ) : Options (1386+2187*k) := @signedAt 1386 2187 9 27 1386 2187 coupon1 coupon43 51 81 0 1 rfl rfl rfl rfl k

theorem cell_2115_2187 (k : ℕ) : Options (2115+2187*k) := @signedAt 2115 2187 9 27 2115 2187 coupon1 coupon44 78 81 0 1 rfl rfl rfl rfl k

theorem cell_657_729 : ∀ k, Options (657+729*k) :=
  split (r:=657) (m:=729) cell_657_2187 cell_1386_2187 cell_2115_2187

theorem cell_171_243 : ∀ k, Options (171+243*k) :=
  split (r:=171) (m:=243) cell_171_729 cell_414_729 cell_657_729

theorem cell_9_81 : ∀ k, Options (9+81*k) :=
  split (r:=9) (m:=81) cell_9_243 cell_90_243 cell_171_243

theorem cell_36_6561 (k : ℕ) : Options (36+6561*k) := @signedAt 36 6561 9 27 36 6561 coupon1 coupon45 1 243 0 1 rfl rfl rfl rfl k

theorem cell_2223_6561 (k : ℕ) : Options (2223+6561*k) := @signedAt 2223 6561 9 27 2223 6561 coupon1 coupon46 82 243 0 1 rfl rfl rfl rfl k

theorem cell_4410_6561 (k : ℕ) : Options (4410+6561*k) := @signedAt 4410 6561 9 27 4410 6561 coupon1 coupon47 163 243 0 1 rfl rfl rfl rfl k

theorem cell_36_2187 : ∀ k, Options (36+2187*k) :=
  split (r:=36) (m:=2187) cell_36_6561 cell_2223_6561 cell_4410_6561

theorem cell_765_19683 (k : ℕ) : Options (765+19683*k) := @directAt 765 19683 765 19683 coupon48 0 1 rfl rfl k

theorem cell_7326_19683 (k : ℕ) : Options (7326+19683*k) := @directAt 7326 19683 7326 19683 coupon49 0 1 rfl rfl k

theorem cell_13887_19683 (k : ℕ) : Options (13887+19683*k) := @directAt 13887 19683 13887 19683 coupon50 0 1 rfl rfl k

theorem cell_765_6561 : ∀ k, Options (765+6561*k) :=
  split (r:=765) (m:=6561) cell_765_19683 cell_7326_19683 cell_13887_19683

theorem cell_2952_59049 (k : ℕ) : Options (2952+59049*k) := @directAt 2952 59049 2952 59049 coupon51 0 1 rfl rfl k

theorem cell_22635_59049 (k : ℕ) : Options (22635+59049*k) := @directAt 22635 59049 22635 59049 coupon52 0 1 rfl rfl k

theorem cell_42318_59049 (k : ℕ) : Options (42318+59049*k) := @directAt 42318 59049 42318 59049 coupon53 0 1 rfl rfl k

theorem cell_2952_19683 : ∀ k, Options (2952+19683*k) :=
  split (r:=2952) (m:=19683) cell_2952_59049 cell_22635_59049 cell_42318_59049

theorem cell_9513_19683 (k : ℕ) : Options (9513+19683*k) := @directAt 9513 19683 9513 19683 coupon54 0 1 rfl rfl k

theorem cell_16074_19683 (k : ℕ) : Options (16074+19683*k) := @directAt 16074 19683 16074 19683 coupon55 0 1 rfl rfl k

theorem cell_2952_6561 : ∀ k, Options (2952+6561*k) :=
  split (r:=2952) (m:=6561) cell_2952_19683 cell_9513_19683 cell_16074_19683

theorem cell_5139_19683 (k : ℕ) : Options (5139+19683*k) := @directAt 5139 19683 5139 19683 coupon56 0 1 rfl rfl k

theorem cell_11700_19683 (k : ℕ) : Options (11700+19683*k) := @signedAt 11700 19683 9 27 11700 19683 coupon1 coupon57 433 729 0 1 rfl rfl rfl rfl k

theorem cell_18261_19683 (k : ℕ) : Options (18261+19683*k) := @signedAt 18261 19683 9 27 18261 19683 coupon1 coupon58 676 729 0 1 rfl rfl rfl rfl k

theorem cell_5139_6561 : ∀ k, Options (5139+6561*k) :=
  split (r:=5139) (m:=6561) cell_5139_19683 cell_11700_19683 cell_18261_19683

theorem cell_765_2187 : ∀ k, Options (765+2187*k) :=
  split (r:=765) (m:=2187) cell_765_6561 cell_2952_6561 cell_5139_6561

theorem cell_1494_6561 (k : ℕ) : Options (1494+6561*k) := @signedAt 1494 6561 9 27 1494 6561 coupon1 coupon59 55 243 0 1 rfl rfl rfl rfl k

theorem cell_3681_6561 (k : ℕ) : Options (3681+6561*k) := @directAt 3681 6561 3681 6561 coupon60 0 1 rfl rfl k

theorem cell_5868_6561 (k : ℕ) : Options (5868+6561*k) := @directAt 5868 6561 5868 6561 coupon61 0 1 rfl rfl k

theorem cell_1494_2187 : ∀ k, Options (1494+2187*k) :=
  split (r:=1494) (m:=2187) cell_1494_6561 cell_3681_6561 cell_5868_6561

theorem cell_36_729 : ∀ k, Options (36+729*k) :=
  split (r:=36) (m:=729) cell_36_2187 cell_765_2187 cell_1494_2187

theorem cell_279_729 (k : ℕ) : Options (279+729*k) := @directAt 279 729 279 729 coupon62 0 1 rfl rfl k

theorem cell_522_729 (k : ℕ) : Options (522+729*k) := @directAt 522 729 522 729 coupon63 0 1 rfl rfl k

theorem cell_36_243 : ∀ k, Options (36+243*k) :=
  split (r:=36) (m:=243) cell_36_729 cell_279_729 cell_522_729

theorem cell_117_243 (k : ℕ) : Options (117+243*k) := @directAt 117 243 117 243 coupon64 0 1 rfl rfl k

theorem cell_198_243 (k : ℕ) : Options (198+243*k) := @directAt 198 243 198 243 coupon65 0 1 rfl rfl k

theorem cell_36_81 : ∀ k, Options (36+81*k) :=
  split (r:=36) (m:=81) cell_36_243 cell_117_243 cell_198_243

theorem cell_63_729 (k : ℕ) : Options (63+729*k) := @directAt 63 729 63 729 coupon66 0 1 rfl rfl k

theorem cell_306_729 (k : ℕ) : Options (306+729*k) := @directAt 306 729 306 729 coupon67 0 1 rfl rfl k

theorem cell_549_729 (k : ℕ) : Options (549+729*k) := @directAt 549 729 549 729 coupon68 0 1 rfl rfl k

theorem cell_63_243 : ∀ k, Options (63+243*k) :=
  split (r:=63) (m:=243) cell_63_729 cell_306_729 cell_549_729

theorem cell_144_243 (k : ℕ) : Options (144+243*k) := @directAt 144 243 144 243 coupon69 0 1 rfl rfl k

theorem cell_225_2187 (k : ℕ) : Options (225+2187*k) := @directAt 225 2187 225 2187 coupon70 0 1 rfl rfl k

theorem cell_954_6561 (k : ℕ) : Options (954+6561*k) := @signedAt 954 6561 9 27 954 6561 coupon1 coupon71 35 243 0 1 rfl rfl rfl rfl k

theorem cell_3141_6561 (k : ℕ) : Options (3141+6561*k) := @signedAt 3141 6561 9 27 3141 6561 coupon1 coupon72 116 243 0 1 rfl rfl rfl rfl k

theorem cell_5328_6561 (k : ℕ) : Options (5328+6561*k) := @directAt 5328 6561 5328 6561 coupon73 0 1 rfl rfl k

theorem cell_954_2187 : ∀ k, Options (954+2187*k) :=
  split (r:=954) (m:=2187) cell_954_6561 cell_3141_6561 cell_5328_6561

theorem cell_1683_2187 (k : ℕ) : Options (1683+2187*k) := @directAt 1683 2187 1683 2187 coupon74 0 1 rfl rfl k

theorem cell_225_729 : ∀ k, Options (225+729*k) :=
  split (r:=225) (m:=729) cell_225_2187 cell_954_2187 cell_1683_2187

theorem cell_468_2187 (k : ℕ) : Options (468+2187*k) := @directAt 468 2187 468 2187 coupon75 0 1 rfl rfl k

theorem cell_1197_2187 (k : ℕ) : Options (1197+2187*k) := @directAt 1197 2187 1197 2187 coupon76 0 1 rfl rfl k

theorem cell_1926_19683 (k : ℕ) : Options (1926+19683*k) := @directAt 1926 19683 1926 19683 coupon77 0 1 rfl rfl k

theorem cell_8487_19683 (k : ℕ) : Options (8487+19683*k) := @directAt 8487 19683 8487 19683 coupon78 0 1 rfl rfl k

theorem cell_15048_19683 (k : ℕ) : Options (15048+19683*k) := @directAt 15048 19683 15048 19683 coupon79 0 1 rfl rfl k

theorem cell_1926_6561 : ∀ k, Options (1926+6561*k) :=
  split (r:=1926) (m:=6561) cell_1926_19683 cell_8487_19683 cell_15048_19683

theorem cell_4113_6561 (k : ℕ) : Options (4113+6561*k) := @directAt 4113 6561 4113 6561 coupon80 0 1 rfl rfl k

theorem cell_6300_19683 (k : ℕ) : Options (6300+19683*k) := @directAt 6300 19683 6300 19683 coupon81 0 1 rfl rfl k

theorem cell_12861_19683 (k : ℕ) : Options (12861+19683*k) := @directAt 12861 19683 12861 19683 coupon82 0 1 rfl rfl k

theorem cell_19422_19683 (k : ℕ) : Options (19422+19683*k) := @signedAt 19422 19683 9 27 19422 19683 coupon1 coupon83 719 729 0 1 rfl rfl rfl rfl k

theorem cell_6300_6561 : ∀ k, Options (6300+6561*k) :=
  split (r:=6300) (m:=6561) cell_6300_19683 cell_12861_19683 cell_19422_19683

theorem cell_1926_2187 : ∀ k, Options (1926+2187*k) :=
  split (r:=1926) (m:=2187) cell_1926_6561 cell_4113_6561 cell_6300_6561

theorem cell_468_729 : ∀ k, Options (468+729*k) :=
  split (r:=468) (m:=729) cell_468_2187 cell_1197_2187 cell_1926_2187

theorem cell_711_2187 (k : ℕ) : Options (711+2187*k) := @directAt 711 2187 711 2187 coupon84 0 1 rfl rfl k

theorem cell_1440_2187 (k : ℕ) : Options (1440+2187*k) := @directAt 1440 2187 1440 2187 coupon85 0 1 rfl rfl k

theorem cell_2169_2187 (k : ℕ) : Options (2169+2187*k) := @signedAt 2169 2187 9 27 2169 2187 coupon1 coupon86 80 81 0 1 rfl rfl rfl rfl k

theorem cell_711_729 : ∀ k, Options (711+729*k) :=
  split (r:=711) (m:=729) cell_711_2187 cell_1440_2187 cell_2169_2187

theorem cell_225_243 : ∀ k, Options (225+243*k) :=
  split (r:=225) (m:=243) cell_225_729 cell_468_729 cell_711_729

theorem cell_63_81 : ∀ k, Options (63+81*k) :=
  split (r:=63) (m:=81) cell_63_243 cell_144_243 cell_225_243

theorem cell_9_27 : ∀ k, Options (9+27*k) :=
  split (r:=9) (m:=27) cell_9_81 cell_36_81 cell_63_81

end CollatzConjecture.Row314Exact62Coupons
