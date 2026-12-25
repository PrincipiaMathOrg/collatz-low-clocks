import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants29
import Collatz.Community.Ledger.Row314Exact62Grants30
import Collatz.Community.Ledger.Row314Exact62Grants31
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_11_729 (k : ℕ) : Options (11+729*k) := @signedAt 11 729 11 729 11 729 coupon1162 coupon1163 0 1 0 1 rfl rfl rfl rfl k

theorem cell_254_729 (k : ℕ) : Options (254+729*k) := @directAt 254 729 254 729 coupon1164 0 1 rfl rfl k

theorem cell_497_2187 (k : ℕ) : Options (497+2187*k) := @directAt 497 2187 497 2187 coupon1165 0 1 rfl rfl k

theorem cell_1226_19683 (k : ℕ) : Options (1226+19683*k) := @directAt 1226 19683 1226 19683 coupon1167 0 1 rfl rfl k

theorem cell_7787_19683 (k : ℕ) : Options (7787+19683*k) := @signedAt 7787 19683 1226 6561 7787 19683 coupon1166 coupon1168 1 3 0 1 rfl rfl rfl rfl k

theorem cell_14348_59049 (k : ℕ) : Options (14348+59049*k) := @signedAt 14348 59049 1226 6561 14348 59049 coupon1166 coupon1169 2 9 0 1 rfl rfl rfl rfl k

theorem cell_34031_59049 (k : ℕ) : Options (34031+59049*k) := @directAt 34031 59049 34031 59049 coupon1170 0 1 rfl rfl k

theorem cell_53714_59049 (k : ℕ) : Options (53714+59049*k) := @directAt 53714 59049 53714 59049 coupon1171 0 1 rfl rfl k

theorem cell_14348_19683 : ∀ k, Options (14348+19683*k) :=
  split (r:=14348) (m:=19683) cell_14348_59049 cell_34031_59049 cell_53714_59049

theorem cell_1226_6561 : ∀ k, Options (1226+6561*k) :=
  split (r:=1226) (m:=6561) cell_1226_19683 cell_7787_19683 cell_14348_19683

theorem cell_3413_6561 (k : ℕ) : Options (3413+6561*k) := @directAt 3413 6561 3413 6561 coupon1172 0 1 rfl rfl k

theorem cell_5600_19683 (k : ℕ) : Options (5600+19683*k) := @directAt 5600 19683 5600 19683 coupon1173 0 1 rfl rfl k

theorem cell_12161_19683 (k : ℕ) : Options (12161+19683*k) := @directAt 12161 19683 12161 19683 coupon1174 0 1 rfl rfl k

theorem cell_18722_19683 (k : ℕ) : Options (18722+19683*k) := @directAt 18722 19683 18722 19683 coupon1175 0 1 rfl rfl k

theorem cell_5600_6561 : ∀ k, Options (5600+6561*k) :=
  split (r:=5600) (m:=6561) cell_5600_19683 cell_12161_19683 cell_18722_19683

theorem cell_1226_2187 : ∀ k, Options (1226+2187*k) :=
  split (r:=1226) (m:=2187) cell_1226_6561 cell_3413_6561 cell_5600_6561

theorem cell_1955_2187 (k : ℕ) : Options (1955+2187*k) := @directAt 1955 2187 1955 2187 coupon1176 0 1 rfl rfl k

theorem cell_497_729 : ∀ k, Options (497+729*k) :=
  split (r:=497) (m:=729) cell_497_2187 cell_1226_2187 cell_1955_2187

theorem cell_11_243 : ∀ k, Options (11+243*k) :=
  split (r:=11) (m:=243) cell_11_729 cell_254_729 cell_497_729

theorem cell_92_6561 (k : ℕ) : Options (92+6561*k) := @directAt 92 6561 92 6561 coupon1177 0 1 rfl rfl k

theorem cell_2279_6561 (k : ℕ) : Options (2279+6561*k) := @directAt 2279 6561 2279 6561 coupon1178 0 1 rfl rfl k

theorem cell_4466_6561 (k : ℕ) : Options (4466+6561*k) := @directAt 4466 6561 4466 6561 coupon1179 0 1 rfl rfl k

theorem cell_92_2187 : ∀ k, Options (92+2187*k) :=
  split (r:=92) (m:=2187) cell_92_6561 cell_2279_6561 cell_4466_6561

theorem cell_821_6561 (k : ℕ) : Options (821+6561*k) := @directAt 821 6561 821 6561 coupon1180 0 1 rfl rfl k

theorem cell_3008_6561 (k : ℕ) : Options (3008+6561*k) := @directAt 3008 6561 3008 6561 coupon1181 0 1 rfl rfl k

theorem cell_5195_6561 (k : ℕ) : Options (5195+6561*k) := @directAt 5195 6561 5195 6561 coupon1182 0 1 rfl rfl k

theorem cell_821_2187 : ∀ k, Options (821+2187*k) :=
  split (r:=821) (m:=2187) cell_821_6561 cell_3008_6561 cell_5195_6561

theorem cell_1550_2187 (k : ℕ) : Options (1550+2187*k) := @directAt 1550 2187 1550 2187 coupon1183 0 1 rfl rfl k

theorem cell_92_729 : ∀ k, Options (92+729*k) :=
  split (r:=92) (m:=729) cell_92_2187 cell_821_2187 cell_1550_2187

theorem cell_335_729 (k : ℕ) : Options (335+729*k) := @directAt 335 729 335 729 coupon1184 0 1 rfl rfl k

theorem cell_578_729 (k : ℕ) : Options (578+729*k) := @directAt 578 729 578 729 coupon1185 0 1 rfl rfl k

theorem cell_92_243 : ∀ k, Options (92+243*k) :=
  split (r:=92) (m:=243) cell_92_729 cell_335_729 cell_578_729

theorem cell_173_2187 (k : ℕ) : Options (173+2187*k) := @directAt 173 2187 173 2187 coupon1187 0 1 rfl rfl k

theorem cell_902_2187 (k : ℕ) : Options (902+2187*k) := @directAt 902 2187 902 2187 coupon1188 0 1 rfl rfl k

theorem cell_1631_6561 (k : ℕ) : Options (1631+6561*k) := @signedAt 1631 6561 173 243 1631 6561 coupon1186 coupon1189 6 27 0 1 rfl rfl rfl rfl k

theorem cell_3818_6561 (k : ℕ) : Options (3818+6561*k) := @directAt 3818 6561 3818 6561 coupon1190 0 1 rfl rfl k

theorem cell_6005_6561 (k : ℕ) : Options (6005+6561*k) := @signedAt 6005 6561 173 243 6005 6561 coupon1186 coupon1191 24 27 0 1 rfl rfl rfl rfl k

theorem cell_1631_2187 : ∀ k, Options (1631+2187*k) :=
  split (r:=1631) (m:=2187) cell_1631_6561 cell_3818_6561 cell_6005_6561

theorem cell_173_729 : ∀ k, Options (173+729*k) :=
  split (r:=173) (m:=729) cell_173_2187 cell_902_2187 cell_1631_2187

theorem cell_416_2187 (k : ℕ) : Options (416+2187*k) := @directAt 416 2187 416 2187 coupon1192 0 1 rfl rfl k

theorem cell_1145_2187 (k : ℕ) : Options (1145+2187*k) := @directAt 1145 2187 1145 2187 coupon1193 0 1 rfl rfl k

theorem cell_1874_6561 (k : ℕ) : Options (1874+6561*k) := @directAt 1874 6561 1874 6561 coupon1194 0 1 rfl rfl k

theorem cell_4061_6561 (k : ℕ) : Options (4061+6561*k) := @signedAt 4061 6561 173 243 4061 6561 coupon1186 coupon1195 16 27 0 1 rfl rfl rfl rfl k

theorem cell_6248_6561 (k : ℕ) : Options (6248+6561*k) := @directAt 6248 6561 6248 6561 coupon1196 0 1 rfl rfl k

theorem cell_1874_2187 : ∀ k, Options (1874+2187*k) :=
  split (r:=1874) (m:=2187) cell_1874_6561 cell_4061_6561 cell_6248_6561

theorem cell_416_729 : ∀ k, Options (416+729*k) :=
  split (r:=416) (m:=729) cell_416_2187 cell_1145_2187 cell_1874_2187

theorem cell_659_729 (k : ℕ) : Options (659+729*k) := @directAt 659 729 659 729 coupon1197 0 1 rfl rfl k

theorem cell_173_243 : ∀ k, Options (173+243*k) :=
  split (r:=173) (m:=243) cell_173_729 cell_416_729 cell_659_729

theorem cell_11_81 : ∀ k, Options (11+81*k) :=
  split (r:=11) (m:=81) cell_11_243 cell_92_243 cell_173_243

theorem cell_38_2187 (k : ℕ) : Options (38+2187*k) := @directAt 38 2187 38 2187 coupon1199 0 1 rfl rfl k

theorem cell_767_6561 (k : ℕ) : Options (767+6561*k) := @directAt 767 6561 767 6561 coupon1200 0 1 rfl rfl k

theorem cell_2954_6561 (k : ℕ) : Options (2954+6561*k) := @directAt 2954 6561 2954 6561 coupon1201 0 1 rfl rfl k

theorem cell_5141_6561 (k : ℕ) : Options (5141+6561*k) := @directAt 5141 6561 5141 6561 coupon1202 0 1 rfl rfl k

theorem cell_767_2187 : ∀ k, Options (767+2187*k) :=
  split (r:=767) (m:=2187) cell_767_6561 cell_2954_6561 cell_5141_6561

theorem cell_1496_2187 (k : ℕ) : Options (1496+2187*k) := @signedAt 1496 2187 1496 2187 38 81 coupon1203 coupon1198 0 1 18 27 rfl rfl rfl rfl k

theorem cell_38_729 : ∀ k, Options (38+729*k) :=
  split (r:=38) (m:=729) cell_38_2187 cell_767_2187 cell_1496_2187

theorem cell_281_729 (k : ℕ) : Options (281+729*k) := @signedAt 281 729 281 729 38 81 coupon1204 coupon1198 0 1 3 9 rfl rfl rfl rfl k

theorem cell_524_2187 (k : ℕ) : Options (524+2187*k) := @directAt 524 2187 524 2187 coupon1205 0 1 rfl rfl k

theorem cell_1253_2187 (k : ℕ) : Options (1253+2187*k) := @directAt 1253 2187 1253 2187 coupon1206 0 1 rfl rfl k

theorem cell_1982_2187 (k : ℕ) : Options (1982+2187*k) := @directAt 1982 2187 1982 2187 coupon1207 0 1 rfl rfl k

theorem cell_524_729 : ∀ k, Options (524+729*k) :=
  split (r:=524) (m:=729) cell_524_2187 cell_1253_2187 cell_1982_2187

theorem cell_38_243 : ∀ k, Options (38+243*k) :=
  split (r:=38) (m:=243) cell_38_729 cell_281_729 cell_524_729

theorem cell_119_729 (k : ℕ) : Options (119+729*k) := @signedAt 119 729 119 729 38 81 coupon1208 coupon1198 0 1 1 9 rfl rfl rfl rfl k

theorem cell_362_729 (k : ℕ) : Options (362+729*k) := @signedAt 362 729 362 729 38 81 coupon1209 coupon1198 0 1 4 9 rfl rfl rfl rfl k

theorem cell_605_6561 (k : ℕ) : Options (605+6561*k) := @signedAt 605 6561 605 6561 38 81 coupon1210 coupon1198 0 1 7 81 rfl rfl rfl rfl k

theorem cell_2792_6561 (k : ℕ) : Options (2792+6561*k) := @directAt 2792 6561 2792 6561 coupon1211 0 1 rfl rfl k

theorem cell_4979_19683 (k : ℕ) : Options (4979+19683*k) := @directAt 4979 19683 4979 19683 coupon1212 0 1 rfl rfl k

theorem cell_11540_19683 (k : ℕ) : Options (11540+19683*k) := @directAt 11540 19683 11540 19683 coupon1213 0 1 rfl rfl k

theorem cell_18101_59049 (k : ℕ) : Options (18101+59049*k) := @directAt 18101 59049 18101 59049 coupon1214 0 1 rfl rfl k

theorem cell_37784_59049 (k : ℕ) : Options (37784+59049*k) := @signedAt 37784 59049 37784 59049 38 81 coupon1215 coupon1198 0 1 466 729 rfl rfl rfl rfl k

theorem cell_57467_59049 (k : ℕ) : Options (57467+59049*k) := @directAt 57467 59049 57467 59049 coupon1216 0 1 rfl rfl k

theorem cell_18101_19683 : ∀ k, Options (18101+19683*k) :=
  split (r:=18101) (m:=19683) cell_18101_59049 cell_37784_59049 cell_57467_59049

theorem cell_4979_6561 : ∀ k, Options (4979+6561*k) :=
  split (r:=4979) (m:=6561) cell_4979_19683 cell_11540_19683 cell_18101_19683

theorem cell_605_2187 : ∀ k, Options (605+2187*k) :=
  split (r:=605) (m:=2187) cell_605_6561 cell_2792_6561 cell_4979_6561

theorem cell_1334_6561 (k : ℕ) : Options (1334+6561*k) := @signedAt 1334 6561 1334 6561 38 81 coupon1217 coupon1198 0 1 16 81 rfl rfl rfl rfl k

theorem cell_3521_6561 (k : ℕ) : Options (3521+6561*k) := @directAt 3521 6561 3521 6561 coupon1218 0 1 rfl rfl k

theorem cell_5708_6561 (k : ℕ) : Options (5708+6561*k) := @signedAt 5708 6561 5708 6561 38 81 coupon1219 coupon1198 0 1 70 81 rfl rfl rfl rfl k

theorem cell_1334_2187 : ∀ k, Options (1334+2187*k) :=
  split (r:=1334) (m:=2187) cell_1334_6561 cell_3521_6561 cell_5708_6561

theorem cell_2063_6561 (k : ℕ) : Options (2063+6561*k) := @directAt 2063 6561 2063 6561 coupon1220 0 1 rfl rfl k

theorem cell_4250_6561 (k : ℕ) : Options (4250+6561*k) := @directAt 4250 6561 4250 6561 coupon1221 0 1 rfl rfl k

theorem cell_6437_6561 (k : ℕ) : Options (6437+6561*k) := @signedAt 6437 6561 6437 6561 38 81 coupon1222 coupon1198 0 1 79 81 rfl rfl rfl rfl k

theorem cell_2063_2187 : ∀ k, Options (2063+2187*k) :=
  split (r:=2063) (m:=2187) cell_2063_6561 cell_4250_6561 cell_6437_6561

theorem cell_605_729 : ∀ k, Options (605+729*k) :=
  split (r:=605) (m:=729) cell_605_2187 cell_1334_2187 cell_2063_2187

theorem cell_119_243 : ∀ k, Options (119+243*k) :=
  split (r:=119) (m:=243) cell_119_729 cell_362_729 cell_605_729

theorem cell_200_729 (k : ℕ) : Options (200+729*k) := @directAt 200 729 200 729 coupon1223 0 1 rfl rfl k

theorem cell_443_729 (k : ℕ) : Options (443+729*k) := @directAt 443 729 443 729 coupon1224 0 1 rfl rfl k

theorem cell_686_6561 (k : ℕ) : Options (686+6561*k) := @directAt 686 6561 686 6561 coupon1225 0 1 rfl rfl k

theorem cell_2873_6561 (k : ℕ) : Options (2873+6561*k) := @signedAt 2873 6561 2873 6561 38 81 coupon1226 coupon1198 0 1 35 81 rfl rfl rfl rfl k

theorem cell_5060_19683 (k : ℕ) : Options (5060+19683*k) := @signedAt 5060 19683 5060 19683 38 81 coupon1227 coupon1198 0 1 62 243 rfl rfl rfl rfl k

theorem cell_11621_19683 (k : ℕ) : Options (11621+19683*k) := @signedAt 11621 19683 11621 19683 38 81 coupon1228 coupon1198 0 1 143 243 rfl rfl rfl rfl k

theorem cell_18182_19683 (k : ℕ) : Options (18182+19683*k) := @directAt 18182 19683 18182 19683 coupon1229 0 1 rfl rfl k

theorem cell_5060_6561 : ∀ k, Options (5060+6561*k) :=
  split (r:=5060) (m:=6561) cell_5060_19683 cell_11621_19683 cell_18182_19683

theorem cell_686_2187 : ∀ k, Options (686+2187*k) :=
  split (r:=686) (m:=2187) cell_686_6561 cell_2873_6561 cell_5060_6561

theorem cell_1415_2187 (k : ℕ) : Options (1415+2187*k) := @directAt 1415 2187 1415 2187 coupon1230 0 1 rfl rfl k

theorem cell_2144_6561 (k : ℕ) : Options (2144+6561*k) := @directAt 2144 6561 2144 6561 coupon1231 0 1 rfl rfl k

theorem cell_4331_6561 (k : ℕ) : Options (4331+6561*k) := @directAt 4331 6561 4331 6561 coupon1232 0 1 rfl rfl k

theorem cell_6518_6561 (k : ℕ) : Options (6518+6561*k) := @directAt 6518 6561 6518 6561 coupon1233 0 1 rfl rfl k

theorem cell_2144_2187 : ∀ k, Options (2144+2187*k) :=
  split (r:=2144) (m:=2187) cell_2144_6561 cell_4331_6561 cell_6518_6561

theorem cell_686_729 : ∀ k, Options (686+729*k) :=
  split (r:=686) (m:=729) cell_686_2187 cell_1415_2187 cell_2144_2187

theorem cell_200_243 : ∀ k, Options (200+243*k) :=
  split (r:=200) (m:=243) cell_200_729 cell_443_729 cell_686_729

theorem cell_38_81 : ∀ k, Options (38+81*k) :=
  split (r:=38) (m:=81) cell_38_243 cell_119_243 cell_200_243

theorem cell_65_243 (k : ℕ) : Options (65+243*k) := @directAt 65 243 65 243 coupon1235 0 1 rfl rfl k

theorem cell_146_729 (k : ℕ) : Options (146+729*k) := @directAt 146 729 146 729 coupon1236 0 1 rfl rfl k

theorem cell_389_729 (k : ℕ) : Options (389+729*k) := @signedAt 389 729 65 81 389 729 coupon1234 coupon1237 4 9 0 1 rfl rfl rfl rfl k

theorem cell_632_729 (k : ℕ) : Options (632+729*k) := @directAt 632 729 632 729 coupon1238 0 1 rfl rfl k

theorem cell_146_243 : ∀ k, Options (146+243*k) :=
  split (r:=146) (m:=243) cell_146_729 cell_389_729 cell_632_729

theorem cell_227_6561 (k : ℕ) : Options (227+6561*k) := @directAt 227 6561 227 6561 coupon1239 0 1 rfl rfl k

theorem cell_2414_19683 (k : ℕ) : Options (2414+19683*k) := @directAt 2414 19683 2414 19683 coupon1240 0 1 rfl rfl k

theorem cell_8975_19683 (k : ℕ) : Options (8975+19683*k) := @directAt 8975 19683 8975 19683 coupon1241 0 1 rfl rfl k

theorem cell_15536_19683 (k : ℕ) : Options (15536+19683*k) := @directAt 15536 19683 15536 19683 coupon1242 0 1 rfl rfl k

theorem cell_2414_6561 : ∀ k, Options (2414+6561*k) :=
  split (r:=2414) (m:=6561) cell_2414_19683 cell_8975_19683 cell_15536_19683

theorem cell_4601_6561 (k : ℕ) : Options (4601+6561*k) := @directAt 4601 6561 4601 6561 coupon1243 0 1 rfl rfl k

theorem cell_227_2187 : ∀ k, Options (227+2187*k) :=
  split (r:=227) (m:=2187) cell_227_6561 cell_2414_6561 cell_4601_6561

theorem cell_956_2187 (k : ℕ) : Options (956+2187*k) := @directAt 956 2187 956 2187 coupon1244 0 1 rfl rfl k

theorem cell_1685_6561 (k : ℕ) : Options (1685+6561*k) := @directAt 1685 6561 1685 6561 coupon1245 0 1 rfl rfl k

theorem cell_3872_6561 (k : ℕ) : Options (3872+6561*k) := @directAt 3872 6561 3872 6561 coupon1246 0 1 rfl rfl k

theorem cell_6059_6561 (k : ℕ) : Options (6059+6561*k) := @signedAt 6059 6561 65 81 6059 6561 coupon1234 coupon1247 74 81 0 1 rfl rfl rfl rfl k

theorem cell_1685_2187 : ∀ k, Options (1685+2187*k) :=
  split (r:=1685) (m:=2187) cell_1685_6561 cell_3872_6561 cell_6059_6561

theorem cell_227_729 : ∀ k, Options (227+729*k) :=
  split (r:=227) (m:=729) cell_227_2187 cell_956_2187 cell_1685_2187

theorem cell_470_2187 (k : ℕ) : Options (470+2187*k) := @directAt 470 2187 470 2187 coupon1248 0 1 rfl rfl k

theorem cell_1199_2187 (k : ℕ) : Options (1199+2187*k) := @directAt 1199 2187 1199 2187 coupon1249 0 1 rfl rfl k

theorem cell_1928_2187 (k : ℕ) : Options (1928+2187*k) := @directAt 1928 2187 1928 2187 coupon1250 0 1 rfl rfl k

theorem cell_470_729 : ∀ k, Options (470+729*k) :=
  split (r:=470) (m:=729) cell_470_2187 cell_1199_2187 cell_1928_2187

theorem cell_713_729 (k : ℕ) : Options (713+729*k) := @signedAt 713 729 65 81 713 729 coupon1234 coupon1251 8 9 0 1 rfl rfl rfl rfl k

theorem cell_227_243 : ∀ k, Options (227+243*k) :=
  split (r:=227) (m:=243) cell_227_729 cell_470_729 cell_713_729

theorem cell_65_81 : ∀ k, Options (65+81*k) :=
  split (r:=65) (m:=81) cell_65_243 cell_146_243 cell_227_243

theorem cell_11_27 : ∀ k, Options (11+27*k) :=
  split (r:=11) (m:=27) cell_11_81 cell_38_81 cell_65_81

end CollatzConjecture.Row314Exact62Coupons
