import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants27
import Collatz.Community.Ledger.Row314Exact62Grants28
import Collatz.Community.Ledger.Row314Exact62Grants29
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_2_729 (k : ℕ) : Options (2+729*k) := @directAt 2 729 2 729 coupon1098 0 1 rfl rfl k

theorem cell_245_2187 (k : ℕ) : Options (245+2187*k) := @signedAt 245 2187 245 2187 2 243 coupon1099 coupon1097 0 1 1 9 rfl rfl rfl rfl k

theorem cell_974_6561 (k : ℕ) : Options (974+6561*k) := @directAt 974 6561 974 6561 coupon1100 0 1 rfl rfl k

theorem cell_3161_19683 (k : ℕ) : Options (3161+19683*k) := @directAt 3161 19683 3161 19683 coupon1101 0 1 rfl rfl k

theorem cell_9722_19683 (k : ℕ) : Options (9722+19683*k) := @directAt 9722 19683 9722 19683 coupon1102 0 1 rfl rfl k

theorem cell_16283_19683 (k : ℕ) : Options (16283+19683*k) := @directAt 16283 19683 16283 19683 coupon1103 0 1 rfl rfl k

theorem cell_3161_6561 : ∀ k, Options (3161+6561*k) :=
  split (r:=3161) (m:=6561) cell_3161_19683 cell_9722_19683 cell_16283_19683

theorem cell_5348_19683 (k : ℕ) : Options (5348+19683*k) := @directAt 5348 19683 5348 19683 coupon1104 0 1 rfl rfl k

theorem cell_11909_19683 (k : ℕ) : Options (11909+19683*k) := @directAt 11909 19683 11909 19683 coupon1105 0 1 rfl rfl k

theorem cell_18470_19683 (k : ℕ) : Options (18470+19683*k) := @directAt 18470 19683 18470 19683 coupon1106 0 1 rfl rfl k

theorem cell_5348_6561 : ∀ k, Options (5348+6561*k) :=
  split (r:=5348) (m:=6561) cell_5348_19683 cell_11909_19683 cell_18470_19683

theorem cell_974_2187 : ∀ k, Options (974+2187*k) :=
  split (r:=974) (m:=2187) cell_974_6561 cell_3161_6561 cell_5348_6561

theorem cell_1703_2187 (k : ℕ) : Options (1703+2187*k) := @directAt 1703 2187 1703 2187 coupon1107 0 1 rfl rfl k

theorem cell_245_729 : ∀ k, Options (245+729*k) :=
  split (r:=245) (m:=729) cell_245_2187 cell_974_2187 cell_1703_2187

theorem cell_488_729 (k : ℕ) : Options (488+729*k) := @signedAt 488 729 488 729 2 243 coupon1108 coupon1097 0 1 2 3 rfl rfl rfl rfl k

theorem cell_2_243 : ∀ k, Options (2+243*k) :=
  split (r:=2) (m:=243) cell_2_729 cell_245_729 cell_488_729

theorem cell_83_729 (k : ℕ) : Options (83+729*k) := @directAt 83 729 83 729 coupon1110 0 1 rfl rfl k

theorem cell_326_2187 (k : ℕ) : Options (326+2187*k) := @signedAt 326 2187 326 2187 83 243 coupon1111 coupon1109 0 1 1 9 rfl rfl rfl rfl k

theorem cell_1055_2187 (k : ℕ) : Options (1055+2187*k) := @directAt 1055 2187 1055 2187 coupon1112 0 1 rfl rfl k

theorem cell_1784_2187 (k : ℕ) : Options (1784+2187*k) := @directAt 1784 2187 1784 2187 coupon1113 0 1 rfl rfl k

theorem cell_326_729 : ∀ k, Options (326+729*k) :=
  split (r:=326) (m:=729) cell_326_2187 cell_1055_2187 cell_1784_2187

theorem cell_569_2187 (k : ℕ) : Options (569+2187*k) := @directAt 569 2187 569 2187 coupon1114 0 1 rfl rfl k

theorem cell_1298_2187 (k : ℕ) : Options (1298+2187*k) := @signedAt 1298 2187 1298 2187 83 243 coupon1115 coupon1109 0 1 5 9 rfl rfl rfl rfl k

theorem cell_2027_19683 (k : ℕ) : Options (2027+19683*k) := @signedAt 2027 19683 2027 19683 83 243 coupon1116 coupon1109 0 1 8 81 rfl rfl rfl rfl k

theorem cell_8588_19683 (k : ℕ) : Options (8588+19683*k) := @directAt 8588 19683 8588 19683 coupon1117 0 1 rfl rfl k

theorem cell_15149_19683 (k : ℕ) : Options (15149+19683*k) := @directAt 15149 19683 15149 19683 coupon1118 0 1 rfl rfl k

theorem cell_2027_6561 : ∀ k, Options (2027+6561*k) :=
  split (r:=2027) (m:=6561) cell_2027_19683 cell_8588_19683 cell_15149_19683

theorem cell_4214_6561 (k : ℕ) : Options (4214+6561*k) := @directAt 4214 6561 4214 6561 coupon1119 0 1 rfl rfl k

theorem cell_6401_6561 (k : ℕ) : Options (6401+6561*k) := @signedAt 6401 6561 6401 6561 83 243 coupon1120 coupon1109 0 1 26 27 rfl rfl rfl rfl k

theorem cell_2027_2187 : ∀ k, Options (2027+2187*k) :=
  split (r:=2027) (m:=2187) cell_2027_6561 cell_4214_6561 cell_6401_6561

theorem cell_569_729 : ∀ k, Options (569+729*k) :=
  split (r:=569) (m:=729) cell_569_2187 cell_1298_2187 cell_2027_2187

theorem cell_83_243 : ∀ k, Options (83+243*k) :=
  split (r:=83) (m:=243) cell_83_729 cell_326_729 cell_569_729

theorem cell_164_243 (k : ℕ) : Options (164+243*k) := @directAt 164 243 164 243 coupon1121 0 1 rfl rfl k

theorem cell_2_81 : ∀ k, Options (2+81*k) :=
  split (r:=2) (m:=81) cell_2_243 cell_83_243 cell_164_243

theorem cell_29_243 (k : ℕ) : Options (29+243*k) := @directAt 29 243 29 243 coupon1122 0 1 rfl rfl k

theorem cell_110_2187 (k : ℕ) : Options (110+2187*k) := @signedAt 110 2187 110 2187 110 243 coupon1124 coupon1123 0 1 0 9 rfl rfl rfl rfl k

theorem cell_839_2187 (k : ℕ) : Options (839+2187*k) := @signedAt 839 2187 839 2187 110 243 coupon1125 coupon1123 0 1 3 9 rfl rfl rfl rfl k

theorem cell_1568_6561 (k : ℕ) : Options (1568+6561*k) := @signedAt 1568 6561 1568 6561 110 243 coupon1126 coupon1123 0 1 6 27 rfl rfl rfl rfl k

theorem cell_3755_6561 (k : ℕ) : Options (3755+6561*k) := @signedAt 3755 6561 3755 6561 110 243 coupon1127 coupon1123 0 1 15 27 rfl rfl rfl rfl k

theorem cell_5942_19683 (k : ℕ) : Options (5942+19683*k) := @directAt 5942 19683 5942 19683 coupon1128 0 1 rfl rfl k

theorem cell_12503_19683 (k : ℕ) : Options (12503+19683*k) := @directAt 12503 19683 12503 19683 coupon1129 0 1 rfl rfl k

theorem cell_19064_19683 (k : ℕ) : Options (19064+19683*k) := @directAt 19064 19683 19064 19683 coupon1130 0 1 rfl rfl k

theorem cell_5942_6561 : ∀ k, Options (5942+6561*k) :=
  split (r:=5942) (m:=6561) cell_5942_19683 cell_12503_19683 cell_19064_19683

theorem cell_1568_2187 : ∀ k, Options (1568+2187*k) :=
  split (r:=1568) (m:=2187) cell_1568_6561 cell_3755_6561 cell_5942_6561

theorem cell_110_729 : ∀ k, Options (110+729*k) :=
  split (r:=110) (m:=729) cell_110_2187 cell_839_2187 cell_1568_2187

theorem cell_353_729 (k : ℕ) : Options (353+729*k) := @signedAt 353 729 353 729 110 243 coupon1131 coupon1123 0 1 1 3 rfl rfl rfl rfl k

theorem cell_596_2187 (k : ℕ) : Options (596+2187*k) := @directAt 596 2187 596 2187 coupon1132 0 1 rfl rfl k

theorem cell_1325_6561 (k : ℕ) : Options (1325+6561*k) := @directAt 1325 6561 1325 6561 coupon1133 0 1 rfl rfl k

theorem cell_3512_19683 (k : ℕ) : Options (3512+19683*k) := @directAt 3512 19683 3512 19683 coupon1134 0 1 rfl rfl k

theorem cell_10073_19683 (k : ℕ) : Options (10073+19683*k) := @directAt 10073 19683 10073 19683 coupon1135 0 1 rfl rfl k

theorem cell_16634_59049 (k : ℕ) : Options (16634+59049*k) := @directAt 16634 59049 16634 59049 coupon1136 0 1 rfl rfl k

theorem cell_36317_59049 (k : ℕ) : Options (36317+59049*k) := @signedAt 36317 59049 36317 59049 110 243 coupon1137 coupon1123 0 1 149 243 rfl rfl rfl rfl k

theorem cell_56000_59049 (k : ℕ) : Options (56000+59049*k) := @signedAt 56000 59049 56000 59049 110 243 coupon1138 coupon1123 0 1 230 243 rfl rfl rfl rfl k

theorem cell_16634_19683 : ∀ k, Options (16634+19683*k) :=
  split (r:=16634) (m:=19683) cell_16634_59049 cell_36317_59049 cell_56000_59049

theorem cell_3512_6561 : ∀ k, Options (3512+6561*k) :=
  split (r:=3512) (m:=6561) cell_3512_19683 cell_10073_19683 cell_16634_19683

theorem cell_5699_6561 (k : ℕ) : Options (5699+6561*k) := @directAt 5699 6561 5699 6561 coupon1139 0 1 rfl rfl k

theorem cell_1325_2187 : ∀ k, Options (1325+2187*k) :=
  split (r:=1325) (m:=2187) cell_1325_6561 cell_3512_6561 cell_5699_6561

theorem cell_2054_2187 (k : ℕ) : Options (2054+2187*k) := @directAt 2054 2187 2054 2187 coupon1140 0 1 rfl rfl k

theorem cell_596_729 : ∀ k, Options (596+729*k) :=
  split (r:=596) (m:=729) cell_596_2187 cell_1325_2187 cell_2054_2187

theorem cell_110_243 : ∀ k, Options (110+243*k) :=
  split (r:=110) (m:=243) cell_110_729 cell_353_729 cell_596_729

theorem cell_191_2187 (k : ℕ) : Options (191+2187*k) := @directAt 191 2187 191 2187 coupon1142 0 1 rfl rfl k

theorem cell_920_2187 (k : ℕ) : Options (920+2187*k) := @signedAt 920 2187 191 243 920 2187 coupon1141 coupon1143 3 9 0 1 rfl rfl rfl rfl k

theorem cell_1649_2187 (k : ℕ) : Options (1649+2187*k) := @directAt 1649 2187 1649 2187 coupon1144 0 1 rfl rfl k

theorem cell_191_729 : ∀ k, Options (191+729*k) :=
  split (r:=191) (m:=729) cell_191_2187 cell_920_2187 cell_1649_2187

theorem cell_434_2187 (k : ℕ) : Options (434+2187*k) := @directAt 434 2187 434 2187 coupon1145 0 1 rfl rfl k

theorem cell_1163_2187 (k : ℕ) : Options (1163+2187*k) := @directAt 1163 2187 1163 2187 coupon1146 0 1 rfl rfl k

theorem cell_1892_2187 (k : ℕ) : Options (1892+2187*k) := @directAt 1892 2187 1892 2187 coupon1147 0 1 rfl rfl k

theorem cell_434_729 : ∀ k, Options (434+729*k) :=
  split (r:=434) (m:=729) cell_434_2187 cell_1163_2187 cell_1892_2187

theorem cell_677_729 (k : ℕ) : Options (677+729*k) := @directAt 677 729 677 729 coupon1148 0 1 rfl rfl k

theorem cell_191_243 : ∀ k, Options (191+243*k) :=
  split (r:=191) (m:=243) cell_191_729 cell_434_729 cell_677_729

theorem cell_29_81 : ∀ k, Options (29+81*k) :=
  split (r:=29) (m:=81) cell_29_243 cell_110_243 cell_191_243

theorem cell_56_243 (k : ℕ) : Options (56+243*k) := @directAt 56 243 56 243 coupon1149 0 1 rfl rfl k

theorem cell_137_243 (k : ℕ) : Options (137+243*k) := @directAt 137 243 137 243 coupon1150 0 1 rfl rfl k

theorem cell_218_729 (k : ℕ) : Options (218+729*k) := @signedAt 218 729 218 729 218 729 coupon1151 coupon1152 0 1 0 1 rfl rfl rfl rfl k

theorem cell_461_2187 (k : ℕ) : Options (461+2187*k) := @directAt 461 2187 461 2187 coupon1153 0 1 rfl rfl k

theorem cell_1190_2187 (k : ℕ) : Options (1190+2187*k) := @directAt 1190 2187 1190 2187 coupon1154 0 1 rfl rfl k

theorem cell_1919_2187 (k : ℕ) : Options (1919+2187*k) := @directAt 1919 2187 1919 2187 coupon1155 0 1 rfl rfl k

theorem cell_461_729 : ∀ k, Options (461+729*k) :=
  split (r:=461) (m:=729) cell_461_2187 cell_1190_2187 cell_1919_2187

theorem cell_704_2187 (k : ℕ) : Options (704+2187*k) := @directAt 704 2187 704 2187 coupon1156 0 1 rfl rfl k

theorem cell_1433_2187 (k : ℕ) : Options (1433+2187*k) := @directAt 1433 2187 1433 2187 coupon1157 0 1 rfl rfl k

theorem cell_2162_6561 (k : ℕ) : Options (2162+6561*k) := @signedAt 2162 6561 2162 2187 2162 6561 coupon1158 coupon1159 0 3 0 1 rfl rfl rfl rfl k

theorem cell_4349_6561 (k : ℕ) : Options (4349+6561*k) := @signedAt 4349 6561 2162 2187 4349 6561 coupon1158 coupon1160 1 3 0 1 rfl rfl rfl rfl k

theorem cell_6536_6561 (k : ℕ) : Options (6536+6561*k) := @directAt 6536 6561 6536 6561 coupon1161 0 1 rfl rfl k

theorem cell_2162_2187 : ∀ k, Options (2162+2187*k) :=
  split (r:=2162) (m:=2187) cell_2162_6561 cell_4349_6561 cell_6536_6561

theorem cell_704_729 : ∀ k, Options (704+729*k) :=
  split (r:=704) (m:=729) cell_704_2187 cell_1433_2187 cell_2162_2187

theorem cell_218_243 : ∀ k, Options (218+243*k) :=
  split (r:=218) (m:=243) cell_218_729 cell_461_729 cell_704_729

theorem cell_56_81 : ∀ k, Options (56+81*k) :=
  split (r:=56) (m:=81) cell_56_243 cell_137_243 cell_218_243

theorem cell_2_27 : ∀ k, Options (2+27*k) :=
  split (r:=2) (m:=27) cell_2_81 cell_29_81 cell_56_81

end CollatzConjecture.Row314Exact62Coupons
