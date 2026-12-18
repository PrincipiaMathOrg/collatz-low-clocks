import Collatz.Community.Ledger.Profile112SecondForms
namespace CollatzConjecture.Profile112SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path74d7 : Tree := (.done [1606,442,1371,1454,705,166,850])
private theorem test74d7 : verify pool buyer (upper buyer) 74 7 path74d7=true := by decide +kernel
theorem proof74d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 74 (2^7) :=
  NativeUpperPathAPI.sound inv fund test74d7
private def path42d9 : Tree := (.done [646,55,1428,1269,954,525,1550,1647])
private theorem test42d9 : verify pool buyer (upper buyer) 42 9 path42d9=true := by decide +kernel
theorem proof42d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 42 (2^9) :=
  NativeUpperPathAPI.sound inv fund test42d9
private def path298d12 : Tree := (.fork (.done [485,493,558,439,1360])
(.done [628,1355,1540,732,42,166,850,1231,712,1647]))
private theorem test298d12 : verify pool buyer (upper buyer) 298 12 path298d12=true := by decide +kernel
theorem proof298d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 298 (2^12) :=
  NativeUpperPathAPI.sound inv fund test298d12
private def path2346d13 : Tree := (.fork (.done [1073,1578,173,748,412])
(.fork (.fork (.fork (.fork (.done [1202,68,638,735])
(.done [1073,312,638]))
(.done [835,990,1091]))
(.done [835,990,439,1360]))
(.fork (.fork (.done [1202,558,640,166,850,1231,397])
(.fork (.fork (.done [1202,960,439,1360])
(.fork (.done [1202,933,1178,321])
(.done [749,640])))
(.done [1202,558,640,1362,950])))
(.fork (.done [749,439,1360])
(.fork (.done [628,923,950])
(.done [628,1355,1356,42,166,850,1231,397]))))))
private theorem test2346d13 : verify pool buyer (upper buyer) 2346 13 path2346d13=true := by decide +kernel
theorem proof2346d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2346 (2^13) :=
  NativeUpperPathAPI.sound inv fund test2346d13
private def path6442d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [835,990,439])
(.done [1402,932,794,927]))
(.fork (.done [628,639,1086,1360])
(.done [1402,1600,42,1230,101])))
(.fork (.fork (.done [1402,932,1454,1229,701])
(.fork (.done [1402,501,152,161])
(.done [1073,173,1091])))
(.done [628,639,439])))
(.done [556,412]))
(.done [1402,1318,439,1360]))
private theorem test6442d13 : verify pool buyer (upper buyer) 6442 13 path6442d13=true := by decide +kernel
theorem proof6442d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6442 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6442d13
private def path1322d11 : Tree := (.fork (.fork (.fork (.fork (.done [1606,442,500,1600])
(.fork (.fork (.fork (.done [1402,1261,1368,1655,421])
(.fork (.done [1073,1292,187])
(.done [628,1587])))
(.done [1402,855,1319,1465]))
(.done [485,493,439,1360])))
(.fork (.done [1402,855,558,439,1360])
(.fork (.done [1402,599,152,1250,161])
(.fork (.fork (.done [1073,1292,1363,166])
(.done [1402,1600]))
(.done [1073,954,944,231,789])))))
(.fork (.done [1610,1197,1319,1600])
(.done [1402,1261,1454,705,152,1250,161])))
(.done [1402,932,1454,705,42,166,850,1231,712,1647]))
private theorem test1322d11 : verify pool buyer (upper buyer) 1322 11 path1322d11=true := by decide +kernel
theorem proof1322d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1322 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1322d11
private def path810d10 : Tree := (.done [1606,442,1371,1454,705,42,166,850])
private theorem test810d10 : verify pool buyer (upper buyer) 810 10 path810d10=true := by decide +kernel
theorem proof810d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 810 (2^10) :=
  NativeUpperPathAPI.sound inv fund test810d10
private def path170d8 : Tree := (.fork (.done [646,1269,954,525,1454,705,42,166,850])
(.fork (.done [646,1269,439,1360])
(.done [646,1269,427,1538,152,161])))
private theorem test170d8 : verify pool buyer (upper buyer) 170 8 path170d8=true := by decide +kernel
theorem proof170d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 170 (2^8) :=
  NativeUpperPathAPI.sound inv fund test170d8
private def path106d9 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [646,1454,1229,1360])
(.done [646,1454,705,734]))
(.done [628,922,1350,152,161]))
(.fork (.done [628,922,1350,734])
(.fork (.done [628,922,1350,42,1314,953])
(.done [1402,1259,232,1600,1314,953]))))
(.fork (.done [628,922,1350,734])
(.fork (.fork (.done [1606,442,1156])
(.fork (.done [628,922,1350,42,1231,712,1647])
(.done [210,651,439])))
(.fork (.done [1086,1313,166,850,585])
(.done [1086,1313,1231,712,1647])))))
(.done [1606,442,500,1600]))
private theorem test106d9 : verify pool buyer (upper buyer) 106 9 path106d9=true := by decide +kernel
theorem proof106d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 106 (2^9) :=
  NativeUpperPathAPI.sound inv fund test106d9
private def path362d10 : Tree := (.fork (.fork (.fork (.fork (.done [370,1665,439])
(.fork (.done [370,1665,640,167,929,1598])
(.fork (.done [1667,1372,1046])
(.done [370,1665,640,850,1231,712,397]))))
(.fork (.fork (.done [370,804,439])
(.fork (.fork (.done [370,1665,1454,1229,950])
(.done [964,42,950]))
(.done [370,1665,1550,1647])))
(.fork (.done [370,1665,993,1085,950])
(.done [370,42,950]))))
(.fork (.fork (.fork (.done [370,1665,993])
(.done [1402,1320,275]))
(.done [485,493,735,1493]))
(.fork (.done [964,1301,1372,272])
(.done [370,1665,1454,1229,701]))))
(.done [596,1600]))
private theorem test362d10 : verify pool buyer (upper buyer) 362 10 path362d10=true := by decide +kernel
theorem proof362d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 362 (2^10) :=
  NativeUpperPathAPI.sound inv fund test362d10
private def path874d10 : Tree := (.fork (.fork (.done [1606,442,1371,703,701])
(.fork (.fork (.done [646,1269,1188,1356,42,1456,161])
(.fork (.fork (.fork (.done [485,493,42,166])
(.fork (.done [264,1308,794,927])
(.done [485,493,1596,1638,1041,161])))
(.fork (.done [1606,442,500,1152])
(.done [485,493,42,1456,996,950])))
(.done [485,493,704,157,950])))
(.done [1606,442,500,1600])))
(.fork (.fork (.done [485,493,569,703,701])
(.fork (.fork (.done [264,899,1091])
(.done [628,922,1356,42,1363,950]))
(.done [1402,1259,952,1231,1112,148])))
(.done [1606,442,500,1600])))
private theorem test874d10 : verify pool buyer (upper buyer) 874 10 path874d10=true := by decide +kernel
theorem proof874d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 874 (2^10) :=
  NativeUpperPathAPI.sound inv fund test874d10
private def path234d8 : Tree := (.done [485,493,1083,834,1425,1296,954,525,1454,705,42,166,850])
private theorem test234d8 : verify pool buyer (upper buyer) 234 8 path234d8=true := by decide +kernel
theorem proof234d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 234 (2^8) :=
  NativeUpperPathAPI.sound inv fund test234d8
private def path26d6 : Tree := (.fork (.done [485,493,1420,1293,954,525,1454,705,42,166,850])
(.fork (.done [485,493,1420,1293,559,426,954,525,1454,705,42,166,850])
(.done [833,1028,1213,78,1215,510,1425,1296,954,525,843,1319,1600])))
private theorem test26d6 : verify pool buyer (upper buyer) 26 6 path26d6=true := by decide +kernel
theorem proof26d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 26 (2^6) :=
  NativeUpperPathAPI.sound inv fund test26d6
private def path58d9 : Tree := (.fork (.fork (.done [485,493,842,1454,705])
(.done [646,95,1329,1269,1564,842,640,850,1231,1647]))
(.fork (.fork (.done [381,1328,965,1564,842,1454,153])
(.fork (.done [485,493,559,1231,1647])
(.done [381,1502,723,1326,131,586,1319,272])))
(.fork (.fork (.fork (.done [381,1502,723,961,439,153])
(.done [646,1319,272]))
(.fork (.fork (.fork (.fork (.done [138,245,1319,272])
(.done [628,1356,415,1597]))
(.fork (.done [1606,1400,82])
(.fork (.done [286,1020,1319,272])
(.done [628,1356,415,1597]))))
(.done [1402,168,1471,1454,357,927]))
(.fork (.done [628,1356,415,1597])
(.done [485,493,559,652,1255]))))
(.done [381,1502,723,961,439,153,1231,1647]))))
private theorem test58d9 : verify pool buyer (upper buyer) 58 9 path58d9=true := by decide +kernel
theorem proof58d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 58 (2^9) :=
  NativeUpperPathAPI.sound inv fund test58d9
end CollatzConjecture.Profile112SecondForest

namespace CollatzConjecture.Profile112SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path314d9 : Tree := (.fork (.done [485,493,842,640,42,166,850,1231,1647])
(.fork (.done [1425,1296,370,439,153,42,166,850,1601,272])
(.fork (.done [1606,932,272])
(.done [1606]))))
private theorem test314d9 : verify pool buyer (upper buyer) 314 9 path314d9=true := by decide +kernel
theorem proof314d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 314 (2^9) :=
  NativeUpperPathAPI.sound inv fund test314d9
private def path186d8 : Tree := (.fork (.done [485,493,454,753,1350,1453,86,1087,954,525,1454,705,42,166,850,1231,1647])
(.fork (.done [381,723,961,1608,1319,933,958,420])
(.fork (.fork (.done [646,1502,439,42,1456,157,950])
(.fork (.fork (.done [646,1502,439])
(.done [646,1049]))
(.done [646,1502,1454,226,701])))
(.done [1425,1296,559]))))
private theorem test186d8 : verify pool buyer (upper buyer) 186 8 path186d8=true := by decide +kernel
theorem proof186d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 186 (2^8) :=
  NativeUpperPathAPI.sound inv fund test186d8
private def path122d7 : Tree := (.fork (.fork (.done [1606,442,1157,1371,1600])
(.done [1606,442,1371,1600]))
(.fork (.done [596,1600])
(.fork (.fork (.done [1436,383,288,722,1319,1600])
(.done [1402,1600]))
(.done [381,1502,1501,1319,1600]))))
private theorem test122d7 : verify pool buyer (upper buyer) 122 7 path122d7=true := by decide +kernel
theorem proof122d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 122 (2^7) :=
  NativeUpperPathAPI.sound inv fund test122d7
private def path6d6 : Tree := (.fork (.fork (.fork (.done [940,724,1515,646,1428,1269,69,777,439,1041,1360])
(.fork (.fork (.done [1081,1579,1606,35,840,1401,905,500,1600])
(.done [1049,1600]))
(.done [1081,688,302,983,972,504,1676,914,439,1041,1360])))
(.fork (.done [1410,447,872,220,289,1186,634,661,1443,1446,1141,1576,1138,1282,1102,1425,1296,1266,405,1120,1319,1600])
(.done [1410,447,872,220,289,1582,325,492,484,1606,500,1600])))
(.fork (.fork (.fork (.fork (.fork (.done [1402,345,1259,1454,950])
(.done [1092,1181,43,950]))
(.done [1410,447,872,289,1049,1454,950]))
(.done [602,303,689,162,979,1292,1107,669,43,950]))
(.done [1564,0,1567,1425,1296,1266,405,1120,1319,1600]))
(.fork (.done [1096,221,873,1618,1670,600,367,1579,1030,1311,874,1425,1296,723,1326,1319,1600])
(.done [1096,289,562,915,1049,1454,950]))))
private theorem test6d6 : verify pool buyer (upper buyer) 6 6 path6d6=true := by decide +kernel
theorem proof6d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^6) :=
  NativeUpperPathAPI.sound inv fund test6d6
private def path38d6 : Tree := (.fork (.fork (.fork (.done [1406,1238,887,1319,1600])
(.fork (.done [1410,447,1350,653,307,273,1600])
(.done [1410,447,940,724,1515,646,538,55,1196,236,887,1319,1600])))
(.done [602,121,982,303,689,1442,660,635,1187,1350,850]))
(.fork (.done [1096,221,648,982,303,689,1579,750,489,981,1395,1485,625,895,547,389,1451,1425,1296,723,1198,807,380,485,493,1585,569,558,1049,524])
(.done [1410,861,737,1579,1288,874,1425,1296,723,1196,236,1049,1370,500,1600])))
private theorem test38d6 : verify pool buyer (upper buyer) 38 6 path38d6=true := by decide +kernel
theorem proof38d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 38 (2^6) :=
  NativeUpperPathAPI.sound inv fund test38d6
private def path22d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1202,1382,1297,1424,826,1583])
(.done [1096,221,737,485,493,271,740]))
(.done [1096,221,737,381,1327,1297,1424,826,1583]))
(.fork (.fork (.done [1410,382,1437,485,493,133,515,849,1349])
(.done [1570,409,1079,485,190,1291,1014,740]))
(.done [222,1207,377,816,329,282,1351])))
(.fork (.fork (.done [1213,485,493,1633,267,186,740,1350,166,850])
(.done [1096,289,940,1517,1515,1425,1296,1350,166,850]))
(.done [1242,466,1140,1447,1073,596,140,501,1371,1454,226,701])))
(.fork (.done [1096,221,648,562,247,1523,596,140,501,1371,1454,927])
(.fork (.fork (.done [1186,634,1425,1296,1326,1454,152,701])
(.done [1579,1212,1029,646,574,746,294,1475,1319]))
(.fork (.done [1096,289,69,616,439,1638,1041,43,226,701])
(.done [1402,272,306,652])))))
private theorem test22d6 : verify pool buyer (upper buyer) 22 6 path22d6=true := by decide +kernel
theorem proof22d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22 (2^6) :=
  NativeUpperPathAPI.sound inv fund test22d6
private def path54d6 : Tree := (.fork (.fork (.fork (.fork (.done [1081,1073,1031,868,635,1187,559,993,43,704,1455,933,429,1554,1115])
(.done [1081,1073,1031,868,635,1187,559,993,429,1554,1115]))
(.done [1081,1073,664,763,1425,1296,723,961,347,1319,501,1371,1454,705,42]))
(.fork (.fork (.done [1092,1181,151,534,1454,226,1360])
(.done [559,836,1144,1085,43,1548,161]))
(.done [1092,1181,1454,166,850])))
(.fork (.done [163,1073,596,140,501,1371,1454,166,850])
(.done [1186,634,869,1288,1448,499,785,1574,117,1417,593,1136,1529,1531,1073,596,140,501,1371,1454,705,42,850])))
private theorem test54d6 : verify pool buyer (upper buyer) 54 6 path54d6=true := by decide +kernel
theorem proof54d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 54 (2^6) :=
  NativeUpperPathAPI.sound inv fund test54d6
private def path14d7 : Tree := (.fork (.fork (.fork (.done [910,1240,1510,370,756,1120,1319,933])
(.done [910,1240,1510,1499,181,5,1239,1319,933]))
(.fork (.fork (.done [1410,862,289,1326,805,1238,439,161])
(.done [1334,649,1396,484,1311,491,315,989,412,1089]))
(.fork (.done [1410,289,281,649,1086,438,1327,961,347,1319,933])
(.done [1410,973,280,288,1326,805,1319,933]))))
(.fork (.done [1410,973,649,991,879,1425,1296,370,756,1454,705,927])
(.done [1061,135,316,451,982,303,689,1522,246,563,649,1086,438,1454,705,927])))
private theorem test14d7 : verify pool buyer (upper buyer) 14 7 path14d7=true := by decide +kernel
theorem proof14d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^7) :=
  NativeUpperPathAPI.sound inv fund test14d7
private def path78d7 : Tree := (.fork (.fork (.fork (.fork (.done [915,1268,647,485,1015,1143,439,1597,1598])
(.done [940,1504,1503,1454,1089]))
(.fork (.fork (.done [915,281,972,1268,647,381,1237,756,128,1427,1319,933])
(.done [1564,1504,1503,1454,1089]))
(.fork (.done [915,1268,647,485,493,1397,559,1350,439,1597,641])
(.done [915,281,288,1268,647,559,1350,1454,850]))))
(.fork (.fork (.done [137,1480,812,559,1350,439,701])
(.done [1564,1454,226,701]))
(.done [1564,1504,198,1503,1454,1089])))
(.done [1172,411,448,563,280,914,1396,492,484,596,1600,1089]))
private theorem test78d7 : verify pool buyer (upper buyer) 78 7 path78d7=true := by decide +kernel
theorem proof78d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 78 (2^7) :=
  NativeUpperPathAPI.sound inv fund test78d7
private def path46d6 : Tree := (.fork (.fork (.fork (.done [1402,933])
(.fork (.fork (.fork (.done [1410,1518,1079,1086,933])
(.done [915,1079,646,685,574,1326]))
(.done [1410,912,687,600,724,1515,1244,882,427,754]))
(.done [1564,1169,0,1567,826,325,1397,427,1538])))
(.fork (.done [1564,1169,0,1567,878,417,990,559,993,305,1144,1085,1350])
(.fork (.done [1410,648,280,1079,559])
(.done [1410,1518,1079,954,525]))))
(.done [1410,648,562,247,1523,485,493,1397,559,1350]))
private theorem test46d6 : verify pool buyer (upper buyer) 46 6 path46d6=true := by decide +kernel
theorem proof46d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 46 (2^6) :=
  NativeUpperPathAPI.sound inv fund test46d6
private def path30d6 : Tree := (.fork (.fork (.fork (.fork (.done [1410,873,446,1059,737,485,740,849,1349,1350])
(.done [1336,1622,485,740,849,1349,1350]))
(.fork (.done [1202,776,589,363,617,68,1510,638,282])
(.done [1202,776,589,363,617,68,1510,1086,43,1455,203,1120,1665,842,1350])))
(.fork (.fork (.done [1410,873,1387,1435,1319,1600,1089])
(.fork (.done [1416,867,1425,1296,1319,1600,1089])
(.done [1410,873,1319,1600,1089])))
(.fork (.fork (.done [1319,1600,1089])
(.done [1096,1086,1148,560,1319,1600,1089]))
(.done [1410,873,1319,1600,1089]))))
(.fork (.fork (.done [1096,221,1454,226,701])
(.done [1570,409,914,982,303,689,162,433,1305,782,559,568,1350]))
(.fork (.fork (.done [1096,289,1618,1670,600,1007,63,967,1237,196,293,1121,202,1319,1600,851,340,1362,1598])
(.done [1570,409,914,439,701]))
(.fork (.done [1096,221,1297,1424,412,585])
(.done [915,281,562,819,485,493,324,827,412,585])))))
private theorem test30d6 : verify pool buyer (upper buyer) 30 6 path30d6=true := by decide +kernel
theorem proof30d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30 (2^6) :=
  NativeUpperPathAPI.sound inv fund test30d6
end CollatzConjecture.Profile112SecondForest

namespace CollatzConjecture.Profile112SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path62d6 : Tree := (.fork (.fork (.fork (.done [1096,289,638,839,1350])
(.fork (.done [1096,289,1618,1670,69,1196,1319,1600,585])
(.done [1096,221,648,562,247,1523,381,538,55,723,1196,1319,843])))
(.fork (.fork (.fork (.done [381,1380,723,1454,226,701])
(.done [381,1380,723,439,1361,701]))
(.done [1564,1454,1598]))
(.fork (.done [782,485,493,1397,1310,1535,1346,1221,1425,1296,439,1350])
(.done [782,381,1380,723,1196,1319,1600,585]))))
(.fork (.fork (.done [1086,766,1350,1600,585])
(.fork (.done [1410,873,1276,69,1237,196,293,1665,439,1360])
(.done [910,143,1055,1515,1425,1296,638,839,1350,1600,585])))
(.fork (.done [1096,289,714,273,1600,585])
(.fork (.fork (.done [1410,873,370,10,1120,1600,585])
(.done [1410,873,1276,1268,54,380,1606,931,1468,932,1600,585]))
(.fork (.done [1096,289,638,558,381,55,1269,296,967,1237,293,1121,1600,585])
(.done [370,10,293,1665,439,161]))))))
private theorem test62d6 : verify pool buyer (upper buyer) 62 6 path62d6=true := by decide +kernel
theorem proof62d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 62 (2^6) :=
  NativeUpperPathAPI.sound inv fund test62d6
private def path1d5 : Tree := (.fork (.fork (.done [485,493,1083,834,1566,1,1565,69,574,1454,226,701])
(.fork (.fork (.done [210,731,288,170,1411,1454,226,701])
(.fork (.done [1454,226,701])
(.done [1606,500,272,1155,333,640])))
(.fork (.done [485,493,43,152,226,701])
(.done [1606,500,43,152,226,701]))))
(.done [1606,500,1318,1454,226,701]))
private theorem test1d5 : verify pool buyer (upper buyer) 1 5 path1d5=true := by decide +kernel
theorem proof1d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^5) :=
  NativeUpperPathAPI.sound inv fund test1d5
private def path17d6 : Tree := (.fork (.fork (.fork (.done [485,493,1083,990,1326,805,1319,501,1371,1087,1454,153,704,701])
(.done [485,493,1083,990,1326,805,1319,501,1371,1087,1454,927]))
(.fork (.fork (.done [485,493,1083,834,372,637,177,639,1454,153,42,640])
(.done [628,1225,1355,993,1294,1350,1454,153,704,161]))
(.done [485,493,1083,834,372,637,177,639,1454,153,1548,161])))
(.fork (.done [485,493,1083,834,1425,1323,370,196,1236,1326,805,1086,43,704,701])
(.fork (.fork (.done [985,1678,1392,52,867,1326,805,1319,501,1371,43,152,701])
(.done [485,493,1083,834,875,1680,896,567,1629,1221,1012,1581,209,1326,805,1319,501,1371,43,152,701]))
(.fork (.fork (.done [316,451,381,1300,62,575,844,464,1086,43,704,161])
(.fork (.done [628,903,838,329,282,43,704,161])
(.done [224,144,381,1300,62,1086,43,704,161])))
(.done [628,1354,922,1249,735,838,329,282,43,704,161])))))
private theorem test17d6 : verify pool buyer (upper buyer) 17 6 path17d6=true := by decide +kernel
theorem proof17d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^6) :=
  NativeUpperPathAPI.sound inv fund test17d6
private def path49d7 : Tree := (.fork (.fork (.fork (.fork (.done [485,493,741,1293,1087,1550,1230])
(.done [485,493]))
(.done [1068,825,1419,1293,1087,1454,925,950]))
(.done [485,493,992,1032,693,1536,1350,1454,392,925,950]))
(.fork (.fork (.done [1326,237,1086,608,495])
(.fork (.done [485,493,569,1086,43,161])
(.done [485,493,1246,1634,1489,1086,43,161])))
(.done [1326,805,1322,1424,1566,1,1565,69,1086,43,157,950])))
private theorem test49d7 : verify pool buyer (upper buyer) 49 7 path49d7=true := by decide +kernel
theorem proof49d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 49 (2^7) :=
  NativeUpperPathAPI.sound inv fund test49d7
private def path113d9 : Tree := (.fork (.done [1326,805,1454,161])
(.fork (.fork (.done [1326,805,1086,1312,127,1039,1547,1041,925,950])
(.fork (.done [1326,805,1454,1361,161])
(.fork (.done [1326,805,703,1228,152,925,950])
(.done [1326,805,1454,152,925,950]))))
(.done [1326,805,1086,43,152,925,950])))
private theorem test113d9 : verify pool buyer (upper buyer) 113 9 path113d9=true := by decide +kernel
theorem proof113d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 113 (2^9) :=
  NativeUpperPathAPI.sound inv fund test113d9
private def path369d9 : Tree := (.fork (.done [1326,805,1086,43,152,925,950])
(.fork (.fork (.fork (.done [1326,805,1454,1361,925,950])
(.fork (.fork (.fork (.done [1326,907,1454,927])
(.done [286,777,1021,272,147,698,1594,59,1545,43,152,925,950]))
(.fork (.done [286,777,1021,272,1492,43,152,925,950])
(.done [286,777,1021,1600,43,152,925,950])))
(.done [1326,805,1319,842,528,496,1466,1493,428,43,152,925,950])))
(.fork (.done [1326,805,1091,13,306,652,851,167,1598])
(.fork (.done [1326,805,1454,1361,712,167,1598])
(.fork (.done [1326,805,992,1149,925,950])
(.fork (.fork (.fork (.done [316,451,1600,1492,1231,167,1598])
(.done [1326,805,1550,45,1112,925,950]))
(.done [736,170,272,178,1231,167,1598]))
(.done [485,1231,167,1598]))))))
(.done [1326,805,1454,161])))
private theorem test369d9 : verify pool buyer (upper buyer) 369 9 path369d9=true := by decide +kernel
theorem proof369d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 369 (2^9) :=
  NativeUpperPathAPI.sound inv fund test369d9
private def path241d10 : Tree := (.fork (.fork (.done [1326,805,842,471,1149,161])
(.fork (.done [1326,805,842,471,1362,161])
(.fork (.done [1326,805,1319,1600])
(.done [628,732]))))
(.fork (.fork (.done [628,732,1149,161])
(.fork (.done [1326,805,842,1370,531,717,1466,43,152,161])
(.done [1326,805,842,1600,43,152,161])))
(.fork (.done [1326,805,1372,1466,43,157,950])
(.fork (.done [1326,805,842,1370,1467,608,495])
(.done [1326,805,471,1149,161])))))
private theorem test241d10 : verify pool buyer (upper buyer) 241 10 path241d10=true := by decide +kernel
theorem proof241d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 241 (2^10) :=
  NativeUpperPathAPI.sound inv fund test241d10
private def path753d11 : Tree := (.fork (.done [1326,805,1319,1600,608,495])
(.fork (.fork (.fork (.done [1326,805,1454,950])
(.done [1326,805,1592,1036,161]))
(.fork (.fork (.done [1326,746,1454,1361,950])
(.done [1326,805,1454,950]))
(.done [1326,805,1454,1361,157,950])))
(.fork (.done [991,1149,161])
(.fork (.done [991,921,1543,1313,161])
(.fork (.fork (.done [1326,805,703,701])
(.done [991,921,1547,414,1543,1313,161]))
(.fork (.done [991,470,706,1109,61])
(.done [991,921,161])))))))
private theorem test753d11 : verify pool buyer (upper buyer) 753 11 path753d11=true := by decide +kernel
theorem proof753d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 753 (2^11) :=
  NativeUpperPathAPI.sound inv fund test753d11
private def path1777d11 : Tree := (.fork (.done [1326,805,1086,471,713,1230,43,152,161])
(.fork (.done [1326,805,1319,1600,1231,712])
(.fork (.fork (.done [628,921,161])
(.done [1326,805,703,701]))
(.done [961,843,1648,1112,161]))))
private theorem test1777d11 : verify pool buyer (upper buyer) 1777 11 path1777d11=true := by decide +kernel
theorem proof1777d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1777 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1777d11
private def path497d9 : Tree := (.done [1326,805,1454,161])
private theorem test497d9 : verify pool buyer (upper buyer) 497 9 path497d9=true := by decide +kernel
theorem proof497d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 497 (2^9) :=
  NativeUpperPathAPI.sound inv fund test497d9
private def path9d5 : Tree := (.fork (.fork (.fork (.done [485,493,741,827,1566,1,1565,1384,1510,1095,541,1431,1509,1454,226,701])
(.fork (.fork (.done [485,493,741,1069])
(.done [1208,622,507,1410,171,289,438]))
(.done [316,451,288,724,1240,438])))
(.fork (.fork (.done [1092,1600,585])
(.fork (.done [485,493,741,1293,470,639,438])
(.done [1202,1382,1095,541,1431,1509,1319,1600,585])))
(.fork (.done [1402,933,1600,585])
(.done [1402,843,438]))))
(.done [1606,1371,933,438]))
private theorem test9d5 : verify pool buyer (upper buyer) 9 5 path9d5=true := by decide +kernel
theorem proof9d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^5) :=
  NativeUpperPathAPI.sound inv fund test9d5
end CollatzConjecture.Profile112SecondForest

namespace CollatzConjecture.Profile112SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path25d5 : Tree := (.fork (.fork (.done [316,451,1410,171,289,1454,226,701])
(.done [316,451,280,914,961,842,32,1048,1454,226,701]))
(.fork (.fork (.done [316,451,1410,171,289,221,873,737,783,486,163,1425,1119,1323,1319,501,1371,933,438])
(.fork (.done [485,493,1176,1489,374,347,1319,599,1656,438])
(.fork (.done [316,451,1410,171,289,703,1228,153,42])
(.done [1606,1371,933,438]))))
(.fork (.fork (.done [316,451,280,914,221,873,737,783,486,163,1223,635,1187,703,701])
(.done [1606,500,1318,370,438]))
(.fork (.fork (.done [316,451,1410,171,289,69,438])
(.done [316,451,1410,171,289,1086,166,951,153,42]))
(.done [485,493,1350,438])))))
private theorem test25d5 : verify pool buyer (upper buyer) 25 5 path25d5=true := by decide +kernel
theorem proof25d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^5) :=
  NativeUpperPathAPI.sound inv fund test25d5
private def path5d6 : Tree := (.fork (.fork (.fork (.done [628,1225,735,766])
(.done [866,892,263,337,542,366,381,1502,1199,1086,438]))
(.fork (.done [628,1225,1350,438])
(.done [1080,280,914,1276,1479,381,1502,1199,574,1319,1600])))
(.fork (.done [1442,310,659,782,736,970,651,1319,1086,438])
(.fork (.done [264,986,1072,688,302,983,1319,842,438])
(.done [1080,1410,961,438]))))
private theorem test5d6 : verify pool buyer (upper buyer) 5 6 path5d6=true := by decide +kernel
theorem proof5d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^6) :=
  NativeUpperPathAPI.sound inv fund test5d6
private def path37d6 : Tree := (.fork (.fork (.fork (.fork (.done [1606,745,1318,703,701])
(.done [485,493,1149,1360,1455,703,701]))
(.done [485,190,1418,1397,703,701]))
(.fork (.done [485,827,878,266,186,765,1454])
(.done [1606,745,1454])))
(.fork (.fork (.done [628,1225,735,470,639,1319,501,443,524,955,1086,438])
(.done [628,1225,735,838,639,1454]))
(.fork (.fork (.fork (.done [1606,1158,1454,1361,701])
(.fork (.done [878,990,438])
(.done [1402,524,955,1086,438])))
(.fork (.done [1402,442,500,703,153,42])
(.done [628,1189,1454])))
(.fork (.done [485,493,741,501,443,1115,640])
(.done [485,493,741,1318,1454])))))
private theorem test37d6 : verify pool buyer (upper buyer) 37 6 path37d6=true := by decide +kernel
theorem proof37d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 37 (2^6) :=
  NativeUpperPathAPI.sound inv fund test37d6
private def path21d8 : Tree := (.fork (.done [485,493,1350,1318,1454,701])
(.fork (.fork (.done [1514,725,272,851])
(.done [628,70,1189,1316,321,851,701]))
(.fork (.fork (.done [485,493,851])
(.done [485,493,851,701]))
(.fork (.fork (.fork (.fork (.fork (.done [628,769,701])
(.done [485,1293,1454,928,20,521]))
(.fork (.done [485,493,851,701])
(.done [485,493,851])))
(.fork (.done [1402,843,851])
(.done [1402,843,851,701])))
(.fork (.done [485,493,851,701])
(.done [485,493,851])))
(.fork (.done [485,493,851])
(.done [485,493,851,701]))))))
private theorem test21d8 : verify pool buyer (upper buyer) 21 8 path21d8=true := by decide +kernel
theorem proof21d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21 (2^8) :=
  NativeUpperPathAPI.sound inv fund test21d8
private def path149d8 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1402,936,1086,1351,238,1636,1149,701])
(.done [875,1454,701]))
(.fork (.fork (.done [875,736,1351,238,1636,1149,701])
(.done [764,219,1454,701]))
(.done [764,219,1319,1600])))
(.fork (.done [485,493,1600])
(.done [764,219,1454,701])))
(.fork (.fork (.fork (.done [764,219,1319,1351,414,390,1149,1598])
(.done [628,1587,414,1149,701]))
(.fork (.done [1319,998,1253])
(.done [1319,1351,238,1636,884,1149,701])))
(.done [764,219,1454,701])))
(.fork (.done [628,1189,1454,701])
(.done [1402,843,1086,1351,1595,1149,701])))
private theorem test149d8 : verify pool buyer (upper buyer) 149 8 path149d8=true := by decide +kernel
theorem proof149d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 149 (2^8) :=
  NativeUpperPathAPI.sound inv fund test149d8
private def path85d7 : Tree := (.fork (.fork (.done [628,1350,1087,816,329,282,1149,701])
(.fork (.done [628,1350,1087,460,1493,608,495])
(.done [485,493,732,470,1589,1191,1149])))
(.done [1402,843,1318,1454,701]))
private theorem test85d7 : verify pool buyer (upper buyer) 85 7 path85d7=true := by decide +kernel
theorem proof85d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 85 (2^7) :=
  NativeUpperPathAPI.sound inv fund test85d7
private def path53d10 : Tree := (.fork (.fork (.done [1402,1261,1318,1454,701])
(.fork (.fork (.done [1402,1261,272,306,1231])
(.done [1319,1600,522,43,161]))
(.done [485,493,1351,1652,43,161])))
(.fork (.fork (.done [485,493,1351,1108,161])
(.fork (.done [874,1454,701])
(.fork (.fork (.done [1402,1261,714,43,927])
(.fork (.done [1402,1261,1318,703,161])
(.done [628,944,1227,395,1642,161])))
(.done [485,493,1075,1108,166,850,1231]))))
(.fork (.done [1402,323,1318,1454,701])
(.fork (.done [628,732,470])
(.done [1402,323,460,959,1651,572,1553,640])))))
private theorem test53d10 : verify pool buyer (upper buyer) 53 10 path53d10=true := by decide +kernel
theorem proof53d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 53 (2^10) :=
  NativeUpperPathAPI.sound inv fund test53d10
private def path565d10 : Tree := (.fork (.fork (.fork (.fork (.done [1402,1261,1318,1454,166,850,1231,60,701])
(.done [1402,1261,1318,1454,394,701]))
(.done [1606,443,43,161]))
(.fork (.fork (.done [628,329,282,1149,43,161])
(.done [1402,1261,1178,1231,395,1645,29]))
(.done [1402,1261,954,522,640])))
(.done [1402,323,1318,1454,701]))
private theorem test565d10 : verify pool buyer (upper buyer) 565 10 path565d10=true := by decide +kernel
theorem proof565d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 565 (2^10) :=
  NativeUpperPathAPI.sound inv fund test565d10
private def path309d9 : Tree := (.fork (.done [485,493,1351,701])
(.done [1402,1261,1318,1454,701]))
private theorem test309d9 : verify pool buyer (upper buyer) 309 9 path309d9=true := by decide +kernel
theorem proof309d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 309 (2^9) :=
  NativeUpperPathAPI.sound inv fund test309d9
private def path181d9 : Tree := (.fork (.fork (.done [552,741,1397,1454])
(.fork (.fork (.done [485,493,1454,43,950])
(.done [1606,745,1087,714,652,43,950]))
(.fork (.done [485,493,1213,412,585,640])
(.fork (.done [485,493,1454,43,950])
(.done [1606,745,1178])))))
(.fork (.fork (.fork (.done [1402,275,933,43,950])
(.done [552,741,1068,43,950]))
(.done [1606,1371,274,43,950]))
(.done [552,1350,272,306,652,43,950])))
private theorem test181d9 : verify pool buyer (upper buyer) 181 9 path181d9=true := by decide +kernel
theorem proof181d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 181 (2^9) :=
  NativeUpperPathAPI.sound inv fund test181d9
private def path437d9 : Tree := (.fork (.fork (.fork (.done [1402,323,1318,1454,149,797,43,152,161])
(.done [1402,323,1318,1454,226,152,161]))
(.done [1402,323,1318,1454,226,153,392,701]))
(.fork (.fork (.done [485,493,638,1356])
(.fork (.done [485,493,1454,701])
(.done [485,493,1454,226,157,950])))
(.done [1402,323,1600])))
private theorem test437d9 : verify pool buyer (upper buyer) 437 9 path437d9=true := by decide +kernel
theorem proof437d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 437 (2^9) :=
  NativeUpperPathAPI.sound inv fund test437d9
end CollatzConjecture.Profile112SecondForest
