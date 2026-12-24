import Collatz.Community.Ledger.Row314Exact62CouponReplay
import Collatz.Community.Ledger.Row314Exact62Grants31
import Collatz.Community.Ledger.Row314Exact62Grants32
import Collatz.Community.Ledger.Row314Exact62Grants33
import Collatz.Community.Ledger.Row314Exact62Grants34
import Collatz.Community.Ledger.Row314Exact62TritCore

namespace CollatzConjecture.Row314Exact62Coupons
open Row314Exact62CouponCore Row314Exact62CouponReplay

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cell_20_2187 (k : ℕ) : Options (20+2187*k) := @directAt 20 2187 20 2187 coupon1253 0 1 rfl rfl k

theorem cell_749_6561 (k : ℕ) : Options (749+6561*k) := @signedAt 749 6561 749 6561 20 243 coupon1254 coupon1252 0 1 3 27 rfl rfl rfl rfl k

theorem cell_2936_6561 (k : ℕ) : Options (2936+6561*k) := @directAt 2936 6561 2936 6561 coupon1255 0 1 rfl rfl k

theorem cell_5123_6561 (k : ℕ) : Options (5123+6561*k) := @signedAt 5123 6561 5123 6561 20 243 coupon1256 coupon1252 0 1 21 27 rfl rfl rfl rfl k

theorem cell_749_2187 : ∀ k, Options (749+2187*k) :=
  split (r:=749) (m:=2187) cell_749_6561 cell_2936_6561 cell_5123_6561

theorem cell_1478_2187 (k : ℕ) : Options (1478+2187*k) := @directAt 1478 2187 1478 2187 coupon1257 0 1 rfl rfl k

theorem cell_20_729 : ∀ k, Options (20+729*k) :=
  split (r:=20) (m:=729) cell_20_2187 cell_749_2187 cell_1478_2187

theorem cell_263_2187 (k : ℕ) : Options (263+2187*k) := @directAt 263 2187 263 2187 coupon1258 0 1 rfl rfl k

theorem cell_992_19683 (k : ℕ) : Options (992+19683*k) := @directAt 992 19683 992 19683 coupon1259 0 1 rfl rfl k

theorem cell_7553_19683 (k : ℕ) : Options (7553+19683*k) := @directAt 7553 19683 7553 19683 coupon1260 0 1 rfl rfl k

theorem cell_14114_19683 (k : ℕ) : Options (14114+19683*k) := @directAt 14114 19683 14114 19683 coupon1261 0 1 rfl rfl k

theorem cell_992_6561 : ∀ k, Options (992+6561*k) :=
  split (r:=992) (m:=6561) cell_992_19683 cell_7553_19683 cell_14114_19683

theorem cell_3179_6561 (k : ℕ) : Options (3179+6561*k) := @signedAt 3179 6561 3179 6561 20 243 coupon1262 coupon1252 0 1 13 27 rfl rfl rfl rfl k

theorem cell_5366_19683 (k : ℕ) : Options (5366+19683*k) := @directAt 5366 19683 5366 19683 coupon1263 0 1 rfl rfl k

theorem cell_11927_19683 (k : ℕ) : Options (11927+19683*k) := @signedAt 11927 19683 11927 19683 20 243 coupon1264 coupon1252 0 1 49 81 rfl rfl rfl rfl k

theorem cell_18488_19683 (k : ℕ) : Options (18488+19683*k) := @directAt 18488 19683 18488 19683 coupon1265 0 1 rfl rfl k

theorem cell_5366_6561 : ∀ k, Options (5366+6561*k) :=
  split (r:=5366) (m:=6561) cell_5366_19683 cell_11927_19683 cell_18488_19683

theorem cell_992_2187 : ∀ k, Options (992+2187*k) :=
  split (r:=992) (m:=2187) cell_992_6561 cell_3179_6561 cell_5366_6561

theorem cell_1721_6561 (k : ℕ) : Options (1721+6561*k) := @directAt 1721 6561 1721 6561 coupon1266 0 1 rfl rfl k

theorem cell_3908_6561 (k : ℕ) : Options (3908+6561*k) := @directAt 3908 6561 3908 6561 coupon1267 0 1 rfl rfl k

theorem cell_6095_19683 (k : ℕ) : Options (6095+19683*k) := @directAt 6095 19683 6095 19683 coupon1268 0 1 rfl rfl k

theorem cell_12656_59049 (k : ℕ) : Options (12656+59049*k) := @directAt 12656 59049 12656 59049 coupon1269 0 1 rfl rfl k

theorem cell_32339_59049 (k : ℕ) : Options (32339+59049*k) := @directAt 32339 59049 32339 59049 coupon1270 0 1 rfl rfl k

theorem cell_52022_59049 (k : ℕ) : Options (52022+59049*k) := @directAt 52022 59049 52022 59049 coupon1271 0 1 rfl rfl k

theorem cell_12656_19683 : ∀ k, Options (12656+19683*k) :=
  split (r:=12656) (m:=19683) cell_12656_59049 cell_32339_59049 cell_52022_59049

theorem cell_19217_19683 (k : ℕ) : Options (19217+19683*k) := @signedAt 19217 19683 19217 19683 20 243 coupon1272 coupon1252 0 1 79 81 rfl rfl rfl rfl k

theorem cell_6095_6561 : ∀ k, Options (6095+6561*k) :=
  split (r:=6095) (m:=6561) cell_6095_19683 cell_12656_19683 cell_19217_19683

theorem cell_1721_2187 : ∀ k, Options (1721+2187*k) :=
  split (r:=1721) (m:=2187) cell_1721_6561 cell_3908_6561 cell_6095_6561

theorem cell_263_729 : ∀ k, Options (263+729*k) :=
  split (r:=263) (m:=729) cell_263_2187 cell_992_2187 cell_1721_2187

theorem cell_506_729 (k : ℕ) : Options (506+729*k) := @directAt 506 729 506 729 coupon1273 0 1 rfl rfl k

theorem cell_20_243 : ∀ k, Options (20+243*k) :=
  split (r:=20) (m:=243) cell_20_729 cell_263_729 cell_506_729

theorem cell_101_729 (k : ℕ) : Options (101+729*k) := @directAt 101 729 101 729 coupon1274 0 1 rfl rfl k

theorem cell_344_6561 (k : ℕ) : Options (344+6561*k) := @directAt 344 6561 344 6561 coupon1275 0 1 rfl rfl k

theorem cell_2531_6561 (k : ℕ) : Options (2531+6561*k) := @directAt 2531 6561 2531 6561 coupon1276 0 1 rfl rfl k

theorem cell_4718_6561 (k : ℕ) : Options (4718+6561*k) := @directAt 4718 6561 4718 6561 coupon1277 0 1 rfl rfl k

theorem cell_344_2187 : ∀ k, Options (344+2187*k) :=
  split (r:=344) (m:=2187) cell_344_6561 cell_2531_6561 cell_4718_6561

theorem cell_1073_2187 (k : ℕ) : Options (1073+2187*k) := @directAt 1073 2187 1073 2187 coupon1278 0 1 rfl rfl k

theorem cell_1802_19683 (k : ℕ) : Options (1802+19683*k) := @directAt 1802 19683 1802 19683 coupon1279 0 1 rfl rfl k

theorem cell_8363_59049 (k : ℕ) : Options (8363+59049*k) := @signedAt 8363 59049 8363 59049 8363 59049 coupon1280 coupon1281 0 1 0 1 rfl rfl rfl rfl k

theorem cell_28046_59049 (k : ℕ) : Options (28046+59049*k) := @directAt 28046 59049 28046 59049 coupon1282 0 1 rfl rfl k

theorem cell_47729_59049 (k : ℕ) : Options (47729+59049*k) := @directAt 47729 59049 47729 59049 coupon1283 0 1 rfl rfl k

theorem cell_8363_19683 : ∀ k, Options (8363+19683*k) :=
  split (r:=8363) (m:=19683) cell_8363_59049 cell_28046_59049 cell_47729_59049

theorem cell_14924_19683 (k : ℕ) : Options (14924+19683*k) := @directAt 14924 19683 14924 19683 coupon1284 0 1 rfl rfl k

theorem cell_1802_6561 : ∀ k, Options (1802+6561*k) :=
  split (r:=1802) (m:=6561) cell_1802_19683 cell_8363_19683 cell_14924_19683

theorem cell_3989_19683 (k : ℕ) : Options (3989+19683*k) := @directAt 3989 19683 3989 19683 coupon1285 0 1 rfl rfl k

theorem cell_10550_19683 (k : ℕ) : Options (10550+19683*k) := @directAt 10550 19683 10550 19683 coupon1286 0 1 rfl rfl k

theorem cell_17111_19683 (k : ℕ) : Options (17111+19683*k) := @directAt 17111 19683 17111 19683 coupon1287 0 1 rfl rfl k

theorem cell_3989_6561 : ∀ k, Options (3989+6561*k) :=
  split (r:=3989) (m:=6561) cell_3989_19683 cell_10550_19683 cell_17111_19683

theorem cell_6176_19683 (k : ℕ) : Options (6176+19683*k) := @signedAt 6176 19683 6176 19683 6176 6561 coupon1289 coupon1288 0 1 0 3 rfl rfl rfl rfl k

theorem cell_12737_19683 (k : ℕ) : Options (12737+19683*k) := @directAt 12737 19683 12737 19683 coupon1290 0 1 rfl rfl k

theorem cell_19298_19683 (k : ℕ) : Options (19298+19683*k) := @signedAt 19298 19683 19298 19683 6176 6561 coupon1291 coupon1288 0 1 2 3 rfl rfl rfl rfl k

theorem cell_6176_6561 : ∀ k, Options (6176+6561*k) :=
  split (r:=6176) (m:=6561) cell_6176_19683 cell_12737_19683 cell_19298_19683

theorem cell_1802_2187 : ∀ k, Options (1802+2187*k) :=
  split (r:=1802) (m:=2187) cell_1802_6561 cell_3989_6561 cell_6176_6561

theorem cell_344_729 : ∀ k, Options (344+729*k) :=
  split (r:=344) (m:=729) cell_344_2187 cell_1073_2187 cell_1802_2187

theorem cell_587_2187 (k : ℕ) : Options (587+2187*k) := @directAt 587 2187 587 2187 coupon1292 0 1 rfl rfl k

theorem cell_1316_2187 (k : ℕ) : Options (1316+2187*k) := @directAt 1316 2187 1316 2187 coupon1293 0 1 rfl rfl k

theorem cell_2045_2187 (k : ℕ) : Options (2045+2187*k) := @directAt 2045 2187 2045 2187 coupon1294 0 1 rfl rfl k

theorem cell_587_729 : ∀ k, Options (587+729*k) :=
  split (r:=587) (m:=729) cell_587_2187 cell_1316_2187 cell_2045_2187

theorem cell_101_243 : ∀ k, Options (101+243*k) :=
  split (r:=101) (m:=243) cell_101_729 cell_344_729 cell_587_729

theorem cell_182_2187 (k : ℕ) : Options (182+2187*k) := @signedAt 182 2187 182 2187 182 2187 coupon1295 coupon1296 0 1 0 1 rfl rfl rfl rfl k

theorem cell_911_19683 (k : ℕ) : Options (911+19683*k) := @signedAt 911 19683 911 19683 911 2187 coupon1298 coupon1297 0 1 0 9 rfl rfl rfl rfl k

theorem cell_7472_19683 (k : ℕ) : Options (7472+19683*k) := @directAt 7472 19683 7472 19683 coupon1299 0 1 rfl rfl k

theorem cell_14033_59049 (k : ℕ) : Options (14033+59049*k) := @directAt 14033 59049 14033 59049 coupon1300 0 1 rfl rfl k

theorem cell_33716_59049 (k : ℕ) : Options (33716+59049*k) := @directAt 33716 59049 33716 59049 coupon1301 0 1 rfl rfl k

theorem cell_53399_59049 (k : ℕ) : Options (53399+59049*k) := @signedAt 53399 59049 53399 59049 911 2187 coupon1302 coupon1297 0 1 24 27 rfl rfl rfl rfl k

theorem cell_14033_19683 : ∀ k, Options (14033+19683*k) :=
  split (r:=14033) (m:=19683) cell_14033_59049 cell_33716_59049 cell_53399_59049

theorem cell_911_6561 : ∀ k, Options (911+6561*k) :=
  split (r:=911) (m:=6561) cell_911_19683 cell_7472_19683 cell_14033_19683

theorem cell_3098_6561 (k : ℕ) : Options (3098+6561*k) := @signedAt 3098 6561 3098 6561 911 2187 coupon1303 coupon1297 0 1 1 3 rfl rfl rfl rfl k

theorem cell_5285_6561 (k : ℕ) : Options (5285+6561*k) := @signedAt 5285 6561 5285 6561 911 2187 coupon1304 coupon1297 0 1 2 3 rfl rfl rfl rfl k

theorem cell_911_2187 : ∀ k, Options (911+2187*k) :=
  split (r:=911) (m:=2187) cell_911_6561 cell_3098_6561 cell_5285_6561

theorem cell_1640_2187 (k : ℕ) : Options (1640+2187*k) := @directAt 1640 2187 1640 2187 coupon1305 0 1 rfl rfl k

theorem cell_182_729 : ∀ k, Options (182+729*k) :=
  split (r:=182) (m:=729) cell_182_2187 cell_911_2187 cell_1640_2187

theorem cell_425_729 (k : ℕ) : Options (425+729*k) := @directAt 425 729 425 729 coupon1306 0 1 rfl rfl k

theorem cell_668_6561 (k : ℕ) : Options (668+6561*k) := @directAt 668 6561 668 6561 coupon1308 0 1 rfl rfl k

theorem cell_2855_6561 (k : ℕ) : Options (2855+6561*k) := @directAt 2855 6561 2855 6561 coupon1309 0 1 rfl rfl k

theorem cell_5042_6561 (k : ℕ) : Options (5042+6561*k) := @directAt 5042 6561 5042 6561 coupon1310 0 1 rfl rfl k

theorem cell_668_2187 : ∀ k, Options (668+2187*k) :=
  split (r:=668) (m:=2187) cell_668_6561 cell_2855_6561 cell_5042_6561

theorem cell_1397_2187 (k : ℕ) : Options (1397+2187*k) := @signedAt 1397 2187 1397 2187 668 729 coupon1311 coupon1307 0 1 1 3 rfl rfl rfl rfl k

theorem cell_2126_6561 (k : ℕ) : Options (2126+6561*k) := @directAt 2126 6561 2126 6561 coupon1312 0 1 rfl rfl k

theorem cell_4313_19683 (k : ℕ) : Options (4313+19683*k) := @directAt 4313 19683 4313 19683 coupon1313 0 1 rfl rfl k

theorem cell_10874_59049 (k : ℕ) : Options (10874+59049*k) := @directAt 10874 59049 10874 59049 coupon1314 0 1 rfl rfl k

theorem cell_30557_59049 (k : ℕ) : Options (30557+59049*k) := @directAt 30557 59049 30557 59049 coupon1315 0 1 rfl rfl k

theorem cell_50240_59049 (k : ℕ) : Options (50240+59049*k) := @directAt 50240 59049 50240 59049 coupon1316 0 1 rfl rfl k

theorem cell_10874_19683 : ∀ k, Options (10874+19683*k) :=
  split (r:=10874) (m:=19683) cell_10874_59049 cell_30557_59049 cell_50240_59049

theorem cell_17435_19683 (k : ℕ) : Options (17435+19683*k) := @signedAt 17435 19683 17435 19683 668 729 coupon1317 coupon1307 0 1 23 27 rfl rfl rfl rfl k

theorem cell_4313_6561 : ∀ k, Options (4313+6561*k) :=
  split (r:=4313) (m:=6561) cell_4313_19683 cell_10874_19683 cell_17435_19683

theorem cell_6500_19683 (k : ℕ) : Options (6500+19683*k) := @directAt 6500 19683 6500 19683 coupon1318 0 1 rfl rfl k

theorem cell_13061_19683 (k : ℕ) : Options (13061+19683*k) := @directAt 13061 19683 13061 19683 coupon1319 0 1 rfl rfl k

theorem cell_19622_19683 (k : ℕ) : Options (19622+19683*k) := @signedAt 19622 19683 19622 19683 668 729 coupon1320 coupon1307 0 1 26 27 rfl rfl rfl rfl k

theorem cell_6500_6561 : ∀ k, Options (6500+6561*k) :=
  split (r:=6500) (m:=6561) cell_6500_19683 cell_13061_19683 cell_19622_19683

theorem cell_2126_2187 : ∀ k, Options (2126+2187*k) :=
  split (r:=2126) (m:=2187) cell_2126_6561 cell_4313_6561 cell_6500_6561

theorem cell_668_729 : ∀ k, Options (668+729*k) :=
  split (r:=668) (m:=729) cell_668_2187 cell_1397_2187 cell_2126_2187

theorem cell_182_243 : ∀ k, Options (182+243*k) :=
  split (r:=182) (m:=243) cell_182_729 cell_425_729 cell_668_729

theorem cell_20_81 : ∀ k, Options (20+81*k) :=
  split (r:=20) (m:=81) cell_20_243 cell_101_243 cell_182_243

theorem cell_47_2187 (k : ℕ) : Options (47+2187*k) := @signedAt 47 2187 47 2187 47 729 coupon1322 coupon1321 0 1 0 3 rfl rfl rfl rfl k

theorem cell_776_2187 (k : ℕ) : Options (776+2187*k) := @signedAt 776 2187 776 2187 47 729 coupon1323 coupon1321 0 1 1 3 rfl rfl rfl rfl k

theorem cell_1505_2187 (k : ℕ) : Options (1505+2187*k) := @directAt 1505 2187 1505 2187 coupon1324 0 1 rfl rfl k

theorem cell_47_729 : ∀ k, Options (47+729*k) :=
  split (r:=47) (m:=729) cell_47_2187 cell_776_2187 cell_1505_2187

theorem cell_290_6561 (k : ℕ) : Options (290+6561*k) := @directAt 290 6561 290 6561 coupon1326 0 1 rfl rfl k

theorem cell_2477_19683 (k : ℕ) : Options (2477+19683*k) := @signedAt 2477 19683 2477 19683 290 729 coupon1327 coupon1325 0 1 3 27 rfl rfl rfl rfl k

theorem cell_9038_19683 (k : ℕ) : Options (9038+19683*k) := @directAt 9038 19683 9038 19683 coupon1328 0 1 rfl rfl k

theorem cell_15599_19683 (k : ℕ) : Options (15599+19683*k) := @directAt 15599 19683 15599 19683 coupon1329 0 1 rfl rfl k

theorem cell_2477_6561 : ∀ k, Options (2477+6561*k) :=
  split (r:=2477) (m:=6561) cell_2477_19683 cell_9038_19683 cell_15599_19683

theorem cell_4664_19683 (k : ℕ) : Options (4664+19683*k) := @directAt 4664 19683 4664 19683 coupon1330 0 1 rfl rfl k

theorem cell_11225_19683 (k : ℕ) : Options (11225+19683*k) := @directAt 11225 19683 11225 19683 coupon1331 0 1 rfl rfl k

theorem cell_17786_19683 (k : ℕ) : Options (17786+19683*k) := @directAt 17786 19683 17786 19683 coupon1332 0 1 rfl rfl k

theorem cell_4664_6561 : ∀ k, Options (4664+6561*k) :=
  split (r:=4664) (m:=6561) cell_4664_19683 cell_11225_19683 cell_17786_19683

theorem cell_290_2187 : ∀ k, Options (290+2187*k) :=
  split (r:=290) (m:=2187) cell_290_6561 cell_2477_6561 cell_4664_6561

theorem cell_1019_2187 (k : ℕ) : Options (1019+2187*k) := @signedAt 1019 2187 1019 2187 290 729 coupon1333 coupon1325 0 1 1 3 rfl rfl rfl rfl k

theorem cell_1748_19683 (k : ℕ) : Options (1748+19683*k) := @directAt 1748 19683 1748 19683 coupon1334 0 1 rfl rfl k

theorem cell_8309_59049 (k : ℕ) : Options (8309+59049*k) := @signedAt 8309 59049 8309 59049 290 729 coupon1335 coupon1325 0 1 11 81 rfl rfl rfl rfl k

theorem cell_27992_59049 (k : ℕ) : Options (27992+59049*k) := @directAt 27992 59049 27992 59049 coupon1336 0 1 rfl rfl k

theorem cell_47675_59049 (k : ℕ) : Options (47675+59049*k) := @directAt 47675 59049 47675 59049 coupon1337 0 1 rfl rfl k

theorem cell_8309_19683 : ∀ k, Options (8309+19683*k) :=
  split (r:=8309) (m:=19683) cell_8309_59049 cell_27992_59049 cell_47675_59049

theorem cell_14870_19683 (k : ℕ) : Options (14870+19683*k) := @directAt 14870 19683 14870 19683 coupon1338 0 1 rfl rfl k

theorem cell_1748_6561 : ∀ k, Options (1748+6561*k) :=
  split (r:=1748) (m:=6561) cell_1748_19683 cell_8309_19683 cell_14870_19683

theorem cell_3935_6561 (k : ℕ) : Options (3935+6561*k) := @directAt 3935 6561 3935 6561 coupon1339 0 1 rfl rfl k

theorem cell_6122_6561 (k : ℕ) : Options (6122+6561*k) := @directAt 6122 6561 6122 6561 coupon1340 0 1 rfl rfl k

theorem cell_1748_2187 : ∀ k, Options (1748+2187*k) :=
  split (r:=1748) (m:=2187) cell_1748_6561 cell_3935_6561 cell_6122_6561

theorem cell_290_729 : ∀ k, Options (290+729*k) :=
  split (r:=290) (m:=729) cell_290_2187 cell_1019_2187 cell_1748_2187

theorem cell_533_729 (k : ℕ) : Options (533+729*k) := @directAt 533 729 533 729 coupon1341 0 1 rfl rfl k

theorem cell_47_243 : ∀ k, Options (47+243*k) :=
  split (r:=47) (m:=243) cell_47_729 cell_290_729 cell_533_729

theorem cell_128_243 (k : ℕ) : Options (128+243*k) := @directAt 128 243 128 243 coupon1342 0 1 rfl rfl k

theorem cell_209_243 (k : ℕ) : Options (209+243*k) := @directAt 209 243 209 243 coupon1343 0 1 rfl rfl k

theorem cell_47_81 : ∀ k, Options (47+81*k) :=
  split (r:=47) (m:=81) cell_47_243 cell_128_243 cell_209_243

theorem cell_74_2187 (k : ℕ) : Options (74+2187*k) := @directAt 74 2187 74 2187 coupon1345 0 1 rfl rfl k

theorem cell_803_6561 (k : ℕ) : Options (803+6561*k) := @directAt 803 6561 803 6561 coupon1346 0 1 rfl rfl k

theorem cell_2990_19683 (k : ℕ) : Options (2990+19683*k) := @directAt 2990 19683 2990 19683 coupon1347 0 1 rfl rfl k

theorem cell_9551_19683 (k : ℕ) : Options (9551+19683*k) := @directAt 9551 19683 9551 19683 coupon1348 0 1 rfl rfl k

theorem cell_16112_19683 (k : ℕ) : Options (16112+19683*k) := @directAt 16112 19683 16112 19683 coupon1349 0 1 rfl rfl k

theorem cell_2990_6561 : ∀ k, Options (2990+6561*k) :=
  split (r:=2990) (m:=6561) cell_2990_19683 cell_9551_19683 cell_16112_19683

theorem cell_5177_6561 (k : ℕ) : Options (5177+6561*k) := @directAt 5177 6561 5177 6561 coupon1350 0 1 rfl rfl k

theorem cell_803_2187 : ∀ k, Options (803+2187*k) :=
  split (r:=803) (m:=2187) cell_803_6561 cell_2990_6561 cell_5177_6561

theorem cell_1532_6561 (k : ℕ) : Options (1532+6561*k) := @signedAt 1532 6561 74 729 1532 6561 coupon1344 coupon1351 2 9 0 1 rfl rfl rfl rfl k

theorem cell_3719_6561 (k : ℕ) : Options (3719+6561*k) := @directAt 3719 6561 3719 6561 coupon1352 0 1 rfl rfl k

theorem cell_5906_6561 (k : ℕ) : Options (5906+6561*k) := @directAt 5906 6561 5906 6561 coupon1353 0 1 rfl rfl k

theorem cell_1532_2187 : ∀ k, Options (1532+2187*k) :=
  split (r:=1532) (m:=2187) cell_1532_6561 cell_3719_6561 cell_5906_6561

theorem cell_74_729 : ∀ k, Options (74+729*k) :=
  split (r:=74) (m:=729) cell_74_2187 cell_803_2187 cell_1532_2187

theorem cell_317_729 (k : ℕ) : Options (317+729*k) := @directAt 317 729 317 729 coupon1354 0 1 rfl rfl k

theorem cell_560_2187 (k : ℕ) : Options (560+2187*k) := @directAt 560 2187 560 2187 coupon1355 0 1 rfl rfl k

theorem cell_1289_6561 (k : ℕ) : Options (1289+6561*k) := @signedAt 1289 6561 1289 6561 1289 2187 coupon1357 coupon1356 0 1 0 3 rfl rfl rfl rfl k

theorem cell_3476_6561 (k : ℕ) : Options (3476+6561*k) := @directAt 3476 6561 3476 6561 coupon1358 0 1 rfl rfl k

theorem cell_5663_19683 (k : ℕ) : Options (5663+19683*k) := @directAt 5663 19683 5663 19683 coupon1359 0 1 rfl rfl k

theorem cell_12224_59049 (k : ℕ) : Options (12224+59049*k) := @directAt 12224 59049 12224 59049 coupon1360 0 1 rfl rfl k

theorem cell_31907_59049 (k : ℕ) : Options (31907+59049*k) := @signedAt 31907 59049 31907 59049 1289 2187 coupon1361 coupon1356 0 1 14 27 rfl rfl rfl rfl k

theorem cell_51590_59049 (k : ℕ) : Options (51590+59049*k) := @directAt 51590 59049 51590 59049 coupon1362 0 1 rfl rfl k

theorem cell_12224_19683 : ∀ k, Options (12224+19683*k) :=
  split (r:=12224) (m:=19683) cell_12224_59049 cell_31907_59049 cell_51590_59049

theorem cell_18785_19683 (k : ℕ) : Options (18785+19683*k) := @directAt 18785 19683 18785 19683 coupon1363 0 1 rfl rfl k

theorem cell_5663_6561 : ∀ k, Options (5663+6561*k) :=
  split (r:=5663) (m:=6561) cell_5663_19683 cell_12224_19683 cell_18785_19683

theorem cell_1289_2187 : ∀ k, Options (1289+2187*k) :=
  split (r:=1289) (m:=2187) cell_1289_6561 cell_3476_6561 cell_5663_6561

theorem cell_2018_6561 (k : ℕ) : Options (2018+6561*k) := @directAt 2018 6561 2018 6561 coupon1365 0 1 rfl rfl k

theorem cell_4205_6561 (k : ℕ) : Options (4205+6561*k) := @signedAt 4205 6561 4205 6561 2018 2187 coupon1366 coupon1364 0 1 1 3 rfl rfl rfl rfl k

theorem cell_6392_19683 (k : ℕ) : Options (6392+19683*k) := @directAt 6392 19683 6392 19683 coupon1367 0 1 rfl rfl k

theorem cell_12953_19683 (k : ℕ) : Options (12953+19683*k) := @directAt 12953 19683 12953 19683 coupon1368 0 1 rfl rfl k

theorem cell_19514_59049 (k : ℕ) : Options (19514+59049*k) := @signedAt 19514 59049 19514 59049 2018 2187 coupon1369 coupon1364 0 1 8 27 rfl rfl rfl rfl k

theorem cell_39197_59049 (k : ℕ) : Options (39197+59049*k) := @signedAt 39197 59049 39197 59049 2018 2187 coupon1370 coupon1364 0 1 17 27 rfl rfl rfl rfl k

theorem cell_58880_59049 (k : ℕ) : Options (58880+59049*k) := @directAt 58880 59049 58880 59049 coupon1371 0 1 rfl rfl k

theorem cell_19514_19683 : ∀ k, Options (19514+19683*k) :=
  split (r:=19514) (m:=19683) cell_19514_59049 cell_39197_59049 cell_58880_59049

theorem cell_6392_6561 : ∀ k, Options (6392+6561*k) :=
  split (r:=6392) (m:=6561) cell_6392_19683 cell_12953_19683 cell_19514_19683

theorem cell_2018_2187 : ∀ k, Options (2018+2187*k) :=
  split (r:=2018) (m:=2187) cell_2018_6561 cell_4205_6561 cell_6392_6561

theorem cell_560_729 : ∀ k, Options (560+729*k) :=
  split (r:=560) (m:=729) cell_560_2187 cell_1289_2187 cell_2018_2187

theorem cell_74_243 : ∀ k, Options (74+243*k) :=
  split (r:=74) (m:=243) cell_74_729 cell_317_729 cell_560_729

theorem cell_155_243 (k : ℕ) : Options (155+243*k) := @directAt 155 243 155 243 coupon1372 0 1 rfl rfl k

theorem cell_236_243 (k : ℕ) : Options (236+243*k) := @directAt 236 243 236 243 coupon1373 0 1 rfl rfl k

theorem cell_74_81 : ∀ k, Options (74+81*k) :=
  split (r:=74) (m:=81) cell_74_243 cell_155_243 cell_236_243

theorem cell_20_27 : ∀ k, Options (20+27*k) :=
  split (r:=20) (m:=27) cell_20_81 cell_47_81 cell_74_81

end CollatzConjecture.Row314Exact62Coupons
