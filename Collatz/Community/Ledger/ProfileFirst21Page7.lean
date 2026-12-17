import Collatz.Community.Ledger.ProfileFirst21Forms
namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path14d9 : Tree := (.fork (.done [956,1285,1226,1455,1413])
(.fork (.done [1271,1452,455,1051,578,1267])
(.fork (.done [1271,138,1285,1412])
(.fork (.done [730,203,1192,848,1233,854,754,448])
(.fork (.done [654,952,1192,848])
(.done [1271,488,1412,274]))))))
private theorem test14d9 : verify pool buyer (upper buyer) 14 9 path14d9=true := by decide +kernel
theorem proof14d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^9) :=
  NativeUpperPathAPI.sound inv fund test14d9
private def path270d9 : Tree := (.fork (.fork (.done [832,1380,1358,687,1226,1455,1413])
(.fork (.fork (.done [1271,578])
(.done [832,1441,1033,1232,995,1161]))
(.fork (.done [832,1126,1429,208,258,1549])
(.fork (.done [1271,1416,1266])
(.fork (.done [832,1126,974,628,1161])
(.done [1271,1379,1468,275]))))))
(.fork (.fork (.fork (.done [956,1150,1221,1482,1136,633])
(.done [956,1150,1221,1232,1086,633]))
(.done [766,729,1322,448]))
(.fork (.done [766,1285,1226,1455,1413])
(.done [832,1441,1033,629,752,631,1136,633]))))
private theorem test270d9 : verify pool buyer (upper buyer) 270 9 path270d9=true := by decide +kernel
theorem proof270d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 270 (2^9) :=
  NativeUpperPathAPI.sound inv fund test270d9
private def path142d8 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [916,951,1285,1482,1058,1161])
(.done [1271,1523,967,1033,755,855,1232,930,357,1161]))
(.done [1271,1523,578,440,1519,1331,1164,450,1196,121,298]))
(.fork (.done [832,1126])
(.fork (.done [730,967])
(.done [1271,1523,1206]))))
(.fork (.fork (.fork (.done [832,1380,1262,1059,1136,633])
(.done [832,326,1429,1376,1136,633]))
(.done [832,326,1429,1285]))
(.done [1271,1416,1266,440,1519,1331,1164,450,1196,121,298])))
(.fork (.fork (.done [654,578,440,1519,1331,1413,1549])
(.done [1271,1523,1379,788,479,1285,1482,1136,633]))
(.fork (.fork (.done [1302,470])
(.fork (.done [956,664,850])
(.done [1271,1523,488])))
(.done [1351,967,1033,448]))))
private theorem test142d8 : verify pool buyer (upper buyer) 142 8 path142d8=true := by decide +kernel
theorem proof142d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 142 (2^8) :=
  NativeUpperPathAPI.sound inv fund test142d8
private def path78d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1271,1379,1052,1161])
(.done [1271,1285,1161]))
(.done [326,1285,207,1161]))
(.done [1271,87,1007,1285,995,1161]))
(.fork (.done [1271,1523,488,1119,1074,1193])
(.done [1271,1523,488])))
(.fork (.done [832,1380,966,1285,736,1455])
(.fork (.done [1271,488,1119,1074,1147,1093,724,1549])
(.fork (.fork (.done [832,1380,1429,630,1161])
(.fork (.done [730,193,1052])
(.done [1271,1523,488])))
(.fork (.done [1113,488])
(.done [730,193,1052]))))))
private theorem test78d7 : verify pool buyer (upper buyer) 78 7 path78d7=true := by decide +kernel
theorem proof78d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 78 (2^7) :=
  NativeUpperPathAPI.sound inv fund test78d7
private def path46d6 : Tree := (.fork (.done [1271,138,624,1113,1429,851,665])
(.done [1271,1523,1437,194,966,1429,851,665]))
private theorem test46d6 : verify pool buyer (upper buyer) 46 6 path46d6=true := by decide +kernel
theorem proof46d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 46 (2^6) :=
  NativeUpperPathAPI.sound inv fund test46d6
private def path30d8 : Tree := (.fork (.fork (.done [1271,1050,826,975,999,794])
(.done [424,1378,488,304,1059,630,1161]))
(.done [1271,1218,1147,1093]))
private theorem test30d8 : verify pool buyer (upper buyer) 30 8 path30d8=true := by decide +kernel
theorem proof30d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30 (2^8) :=
  NativeUpperPathAPI.sound inv fund test30d8
private def path158d9 : Tree := (.fork (.fork (.fork (.done [1380,999])
(.done [1380,1226,1455,1330]))
(.fork (.fork (.done [1212,1033,1059,1136,633])
(.done [1271,1050,1059,1136,633]))
(.done [956,553,281,1316,1059,1136,633])))
(.fork (.done [1271,1113,986,479,974,1161])
(.done [1271,1378,488,999])))
private theorem test158d9 : verify pool buyer (upper buyer) 158 9 path158d9=true := by decide +kernel
theorem proof158d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 158 (2^9) :=
  NativeUpperPathAPI.sound inv fund test158d9
private def path414d9 : Tree := (.fork (.fork (.fork (.done [424,1468,1413,1233,754,448])
(.fork (.done [1271,1468])
(.fork (.done [1271,702,1480,1322,448])
(.fork (.done [424,1468,551,206,1232])
(.done [424,1468,551,1161])))))
(.fork (.fork (.fork (.done [1249,1526,614,1135])
(.done [424,921]))
(.done [1126,1525]))
(.done [1271,578,440,1331])))
(.done [1271,1218,1147,1093]))
private theorem test414d9 : verify pool buyer (upper buyer) 414 9 path414d9=true := by decide +kernel
theorem proof414d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 414 (2^9) :=
  NativeUpperPathAPI.sound inv fund test414d9
private def path94d7 : Tree := (.done [1271,1052,1356,1258,1041,1118,974,976])
private theorem test94d7 : verify pool buyer (upper buyer) 94 7 path94d7=true := by decide +kernel
theorem proof94d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 94 (2^7) :=
  NativeUpperPathAPI.sound inv fund test94d7
private def path62d8 : Tree := (.fork (.done [1271,1113,1429,1284])
(.fork (.done [1271,1113,1429,433,686,976,1033,448])
(.fork (.fork (.done [1271,578,1267,1033,630,1161])
(.done [1271,578,1267,1033,1136,633]))
(.fork (.fork (.done [1271,578,1267,1330])
(.done [1271,1113,1032,1322,1232,448]))
(.fork (.done [956,433,752,631,1136,633])
(.done [956,433,976,1316,1158,752,1161]))))))
private theorem test62d8 : verify pool buyer (upper buyer) 62 8 path62d8=true := by decide +kernel
theorem proof62d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 62 (2^8) :=
  NativeUpperPathAPI.sound inv fund test62d8
private def path190d11 : Tree := (.fork (.fork (.fork (.done [326,1418,1548])
(.done [326,488,551,755,1232]))
(.done [1271,330,847,70]))
(.fork (.fork (.fork (.fork (.done [956,281,1119,1455,999])
(.done [1126,1032,1119]))
(.done [1126,1032,1238]))
(.done [326,1418,70]))
(.done [1126,1032,1316,1158,1161])))
private theorem test190d11 : verify pool buyer (upper buyer) 190 11 path190d11=true := by decide +kernel
theorem proof190d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 190 (2^11) :=
  NativeUpperPathAPI.sound inv fund test190d11
private def path1214d14 : Tree := (.fork (.fork (.fork (.done [1271,1052,631,1136,448])
(.fork (.done [1271,1052,631])
(.done [1271,330,847,999])))
(.fork (.done [1271,1052,631])
(.done [1271,330,847,999])))
(.done [1271,1050,1032,1548,724]))
private theorem test1214d14 : verify pool buyer (upper buyer) 1214 14 path1214d14=true := by decide +kernel
theorem proof1214d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1214 (2^14) :=
  NativeUpperPathAPI.sound inv fund test1214d14
private def path9406d15 : Tree := (.fork (.fork (.fork (.fork (.done [1271,1050,1376])
(.done [1271,1050,433,1158,1161]))
(.done [1271,1050,1119,631,1058,18,1541,1161]))
(.fork (.fork (.fork (.done [1271,866,976])
(.done [1271,1432]))
(.done [965,1486,259]))
(.fork (.done [1271,1432,393,1414])
(.done [1271,1119,631,1058,18,1541,1161]))))
(.done [1271,488,1000,639,1548,724]))
private theorem test9406d15 : verify pool buyer (upper buyer) 9406 15 path9406d15=true := by decide +kernel
theorem proof9406d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9406 (2^15) :=
  NativeUpperPathAPI.sound inv fund test9406d15
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path25790d15 : Tree := (.fork (.fork (.fork (.fork (.done [1271,1313,393,1164])
(.done [1212,1032,1548,724]))
(.fork (.fork (.done [1468,1414,724])
(.done [1490,409,1164]))
(.fork (.done [1351,551,448])
(.done [965,296,448]))))
(.fork (.done [1271,1313,393,1164])
(.done [1212,1032,1548,724])))
(.fork (.done [1271,1313,393,1164])
(.done [1271,1313,393,999,724])))
private theorem test25790d15 : verify pool buyer (upper buyer) 25790 15 path25790d15=true := by decide +kernel
theorem proof25790d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25790 (2^15) :=
  NativeUpperPathAPI.sound inv fund test25790d15
private def path5310d13 : Tree := (.done [1271,578,440])
private theorem test5310d13 : verify pool buyer (upper buyer) 5310 13 path5310d13=true := by decide +kernel
theorem proof5310d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5310 (2^13) :=
  NativeUpperPathAPI.sound inv fund test5310d13
private def path3262d12 : Tree := (.done [1271,641,1550,551,571,1161])
private theorem test3262d12 : verify pool buyer (upper buyer) 3262 12 path3262d12=true := by decide +kernel
theorem proof3262d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3262 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3262d12
private def path702d10 : Tree := (.done [1271,1113,1478,840,1032])
private theorem test702d10 : verify pool buyer (upper buyer) 702 10 path702d10=true := by decide +kernel
theorem proof702d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 702 (2^10) :=
  NativeUpperPathAPI.sound inv fund test702d10
private def path446d9 : Tree := (.fork (.fork (.done [1378,470,974,1032])
(.fork (.fork (.fork (.done [1271,1313,1227,630,1161])
(.done [1271,1052,630,1161]))
(.done [1378,470,1376,630,1161]))
(.done [816,1463,630,1161])))
(.fork (.done [1378,470,551,1232,1542,1482,630,1161])
(.fork (.done [1130,1018,732,448])
(.done [1378,470,974,207,1232,448]))))
private theorem test446d9 : verify pool buyer (upper buyer) 446 9 path446d9=true := by decide +kernel
theorem proof446d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 446 (2^9) :=
  NativeUpperPathAPI.sound inv fund test446d9
private def path126d8 : Tree := (.done [1271,1113,967,295,743,1279,479,1119,1481,851,665])
private theorem test126d8 : verify pool buyer (upper buyer) 126 8 path126d8=true := by decide +kernel
theorem proof126d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 126 (2^8) :=
  NativeUpperPathAPI.sound inv fund test126d8
private def path254d8 : Tree := (.fork (.fork (.fork (.done [1271,578,1267,1413])
(.done [1271,578,1267,70]))
(.fork (.fork (.done [1212,1437,1062,854,1232,630,1161])
(.fork (.fork (.done [1485,939,630,1161])
(.done [1485,630,1161]))
(.fork (.done [578,1267,70])
(.done [578,440]))))
(.done [1378,470,1033,206,448])))
(.fork (.done [1271,578,1267,70])
(.fork (.fork (.done [1271,578,1267])
(.done [1212,470,1033]))
(.fork (.fork (.done [1271,479,304,1059,630,1161])
(.fork (.done [1126,299,120,630,1161])
(.done [1271,479,159,1482,630,1161])))
(.fork (.done [1299,470,1033])
(.done [1271,578,1267]))))))
private theorem test254d8 : verify pool buyer (upper buyer) 254 8 path254d8=true := by decide +kernel
theorem proof254d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 254 (2^8) :=
  NativeUpperPathAPI.sound inv fund test254d8
private def path1d5 : Tree := (.fork (.fork (.fork (.done [1046,1178,578,440,1313,430,1455,1413])
(.fork (.done [1299,1468,313,1413])
(.done [832,1378,488,1119,1406,849,383,1031,840,1284,448])))
(.fork (.done [1046,1178,578,440,1519])
(.fork (.done [1046,1178,578,440])
(.fork (.fork (.done [540,203,1356,848,1403,1480])
(.fork (.fork (.done [1046,1178,578,440,998])
(.fork (.done [832,816,479,1238,574,998])
(.done [1271,974,1059])))
(.done [956,553,551,1233,563])))
(.done [832,1378,1358,687,976,448])))))
(.fork (.fork (.done [832,1441,488,1466,313,1413])
(.fork (.done [832,1441,488,1466,313,1330])
(.done [1046,1178,203,479,974,1059])))
(.done [1046,1178,661,290,479,1119,448])))
private theorem test1d5 : verify pool buyer (upper buyer) 1 5 path1d5=true := by decide +kernel
theorem proof1d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^5) :=
  NativeUpperPathAPI.sound inv fund test1d5
private def path17d6 : Tree := (.done [832,326,1383,578,1310,744,1309,1505,404,720,748,1413])
private theorem test17d6 : verify pool buyer (upper buyer) 17 6 path17d6=true := by decide +kernel
theorem proof17d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^6) :=
  NativeUpperPathAPI.sound inv fund test17d6
private def path49d8 : Tree := (.fork (.fork (.fork (.fork (.done [832,1126,1336,1284,1059])
(.done [832,1441,61]))
(.done [1299,1468]))
(.fork (.fork (.done [832,1438,1284,977,1059])
(.done [832,1126,1418]))
(.done [832,1126,1336,1284,754,1323,448])))
(.fork (.done [1212,690,1238])
(.fork (.done [1302,578,347])
(.fork (.done [1126,1466])
(.fork (.done [1212,690])
(.done [1212,690,749,499]))))))
private theorem test49d8 : verify pool buyer (upper buyer) 49 8 path49d8=true := by decide +kernel
theorem proof49d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 49 (2^8) :=
  NativeUpperPathAPI.sound inv fund test49d8
private def path177d9 : Tree := (.done [730,1280,971,974,448])
private theorem test177d9 : verify pool buyer (upper buyer) 177 9 path177d9=true := by decide +kernel
theorem proof177d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 177 (2^9) :=
  NativeUpperPathAPI.sound inv fund test177d9
private def path433d10 : Tree := (.fork (.fork (.fork (.done [1299,1262,571,16,1161])
(.done [832,1441,488,1284,448]))
(.fork (.fork (.fork (.fork (.done [1271,1284,448])
(.fork (.done [1299,1468])
(.done [700,690,1413])))
(.done [1271,999,724,71]))
(.fork (.fork (.done [832,816,827])
(.done [1299,690]))
(.done [1299,1468])))
(.done [832,1441,1416])))
(.done [1299,1468,566,687,1059]))
private theorem test433d10 : verify pool buyer (upper buyer) 433 10 path433d10=true := by decide +kernel
theorem proof433d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 433 (2^10) :=
  NativeUpperPathAPI.sound inv fund test433d10
private def path945d10 : Tree := (.fork (.fork (.done [1212,1416,1266])
(.fork (.done [1299,1304,1535,448])
(.fork (.done [1212,690])
(.fork (.done [1212,488,362,502,121,298])
(.done [832,1126,496])))))
(.fork (.fork (.done [1212,488,1313,687,1059])
(.fork (.fork (.done [1299,921])
(.done [832,609,1313,629,631]))
(.done [1212,488,1284,448])))
(.fork (.fork (.fork (.done [1212,1437])
(.fork (.done [1299,1370])
(.done [1212,61])))
(.fork (.done [965,1177,1262,1065,1323,448])
(.fork (.done [171,1554,1262,857,1323,448])
(.done [1299,1468,448]))))
(.done [832,1126,470]))))
private theorem test945d10 : verify pool buyer (upper buyer) 945 10 path945d10=true := by decide +kernel
theorem proof945d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 945 (2^10) :=
  NativeUpperPathAPI.sound inv fund test945d10
private def path113d8 : Tree := (.fork (.fork (.fork (.done [1140,534,1313,448])
(.fork (.done [1126,1466,313])
(.done [1126,1466,313,1413])))
(.fork (.fork (.done [1212,1262,448])
(.fork (.done [1212,61,1525,980])
(.fork (.done [1212,1262])
(.fork (.done [1212,1284,855,1233,563])
(.done [1302,479,551,932,563])))))
(.done [1126,1466,313])))
(.fork (.fork (.fork (.fork (.fork (.done [1271,1336])
(.done [1302,193,1218]))
(.done [1212,61]))
(.done [832,1126,470]))
(.done [1299,1468]))
(.fork (.done [1212,1118,362,121,298])
(.done [832,1126,470]))))
private theorem test113d8 : verify pool buyer (upper buyer) 113 8 path113d8=true := by decide +kernel
theorem proof113d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 113 (2^8) :=
  NativeUpperPathAPI.sound inv fund test113d8
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path241d8 : Tree := (.fork (.fork (.done [538,243,1052,556])
(.done [1378,488,1118]))
(.fork (.fork (.done [1126,1336,974])
(.done [832,1378,488,1118]))
(.fork (.fork (.fork (.done [1378,488,962,513,158])
(.done [1348,673,578,367,346]))
(.fork (.done [832,1378,1118])
(.done [1299,578,440])))
(.fork (.done [832,1126,1336,974])
(.done [832,326,1118])))))
private theorem test241d8 : verify pool buyer (upper buyer) 241 8 path241d8=true := by decide +kernel
theorem proof241d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 241 (2^8) :=
  NativeUpperPathAPI.sound inv fund test241d8
private def path9d4 : Tree := (.fork (.fork (.done [832,578,440,1519])
(.fork (.done [426,222,526,203,100,479,1313,1455,1413])
(.done [832,1130,812,578,440])))
(.fork (.done [832,375,1107,578,440])
(.fork (.fork (.done [832,1378,488,1466])
(.done [832,1126,1284,1322,448]))
(.fork (.fork (.done [832,1378,488,1466])
(.fork (.fork (.fork (.done [832,1378,488])
(.done [832,1378,1313,1481]))
(.fork (.fork (.done [832,1378,1284])
(.done [832,1378,488]))
(.done [832,1380])))
(.fork (.done [832,1378,488])
(.done [832,1378,1313,1050]))))
(.done [1271,1313,430,1455])))))
private theorem test9d4 : verify pool buyer (upper buyer) 9 4 path9d4=true := by decide +kernel
theorem proof9d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^4) :=
  NativeUpperPathAPI.sound inv fund test9d4
private def path5d3 : Tree := (.fork (.fork (.done [832,1126,966,1284,448])
(.fork (.fork (.fork (.done [832,967,1284])
(.done [1378,578,1267]))
(.done [1378,488,1284,304,1059]))
(.fork (.done [1378,488,1284])
(.done [1378,578,1267]))))
(.fork (.fork (.done [832,816,967,1313,430,1455,1413])
(.done [832,1126,489,578,440,1519,1331,1413]))
(.done [832,1126,1436,1052,556,1481,851,665,1285,1313,430,1455,1413])))
private theorem test5d3 : verify pool buyer (upper buyer) 5 3 path5d3=true := by decide +kernel
theorem proof5d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^3) :=
  NativeUpperPathAPI.sound inv fund test5d3
private def path3d4 : Tree := (.fork (.fork (.done [832,326,608,1280,971])
(.fork (.done [832,326,990,80,744,1309,1505])
(.done [832,326,1523,488])))
(.fork (.fork (.done [1494,1035,1141,1113,1051,1059,622])
(.fork (.done [832,326,488,974,1059])
(.done [832,816,1009,578,440,622])))
(.fork (.done [1271,1379,1280,971])
(.fork (.fork (.done [1271,1379,1113])
(.done [1271,488]))
(.fork (.done [1271,488,974,1059,622])
(.done [1271,488,974,1059,1322,448]))))))
private theorem test3d4 : verify pool buyer (upper buyer) 3 4 path3d4=true := by decide +kernel
theorem proof3d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^4) :=
  NativeUpperPathAPI.sound inv fund test3d4
private def path11d5 : Tree := (.fork (.fork (.done [832,326,966,1112,1218,684,1051,1118,1461,1375])
(.fork (.done [832,1126,470])
(.done [400,300,1050,591,1054,1505,1481,851,665,1033,1482])))
(.fork (.fork (.done [832,1378,578])
(.fork (.done [832,1378,1522,1468])
(.done [400,300,1416,1266,440])))
(.done [832,1378,578,1413,622])))
private theorem test11d5 : verify pool buyer (upper buyer) 11 5 path11d5=true := by decide +kernel
theorem proof11d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^5) :=
  NativeUpperPathAPI.sound inv fund test11d5
private def path27d7 : Tree := (.fork (.fork (.fork (.done [1271,578,347,1266,440])
(.done [1271,1105,699,1416,1266,440]))
(.done [1280,971,1119,221,602,1161]))
(.fork (.done [1271,578,1413])
(.done [832,1126,799,1006,1416,1266,440])))
private theorem test27d7 : verify pool buyer (upper buyer) 27 7 path27d7=true := by decide +kernel
theorem proof27d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 27 (2^7) :=
  NativeUpperPathAPI.sound inv fund test27d7
private def path91d9 : Tree := (.fork (.fork (.fork (.done [1271,1437,1118])
(.done [1271,1437,1118,1164,622]))
(.done [1271,578]))
(.fork (.done [1271,578,1413,1483,1197])
(.fork (.fork (.done [1271,966,1330,448])
(.done [1271,488,1330,622]))
(.done [1271,548,838,780,1147,1093,998,1521]))))
private theorem test91d9 : verify pool buyer (upper buyer) 91 9 path91d9=true := by decide +kernel
theorem proof91d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 91 (2^9) :=
  NativeUpperPathAPI.sound inv fund test91d9
private def path347d10 : Tree := (.done [1271,990,843,1483,1197])
private theorem test347d10 : verify pool buyer (upper buyer) 347 10 path347d10=true := by decide +kernel
theorem proof347d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 347 (2^10) :=
  NativeUpperPathAPI.sound inv fund test347d10
private def path859d11 : Tree := (.done [203,1468,1032,448])
private theorem test859d11 : verify pool buyer (upper buyer) 859 11 path859d11=true := by decide +kernel
theorem proof859d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 859 (2^11) :=
  NativeUpperPathAPI.sound inv fund test859d11
private def path1883d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [832,1485,1266,440])
(.done [1271,578,1266,440]))
(.done [1271,1118,602,1161]))
(.done [1275,1050,1326,448]))
(.done [1275,974,1416,1266,440]))
(.fork (.done [1271,1262,995,1326,448])
(.fork (.fork (.fork (.fork (.done [730,1463,1521,406])
(.fork (.done [1271,1262,992,62,16,1161])
(.done [1485,622])))
(.done [1271,578,602,1161]))
(.fork (.fork (.done [832,730,362,1545,440])
(.fork (.done [1271,578,602,1161])
(.done [832,1126,159,512,1197])))
(.done [1271,1262,992,62,16,1161])))
(.done [1271,578,159,512,448]))))
private theorem test1883d13 : verify pool buyer (upper buyer) 1883 13 path1883d13=true := by decide +kernel
theorem proof1883d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1883 (2^13) :=
  NativeUpperPathAPI.sound inv fund test1883d13
private def path5979d13 : Tree := (.fork (.done [1113,1305,996,448])
(.fork (.fork (.fork (.fork (.fork (.fork (.done [1271,1410,1161])
(.done [1485,448]))
(.done [1126,470,602,292,155,1161]))
(.done [1271,1262,622]))
(.done [1271,1262,448]))
(.done [1280,971,1164,622]))
(.fork (.fork (.done [1280,971,1376,448])
(.done [1485,1165,1376,622]))
(.fork (.fork (.done [1280,971,1376,448])
(.done [1280,971,1376,622]))
(.done [1271,1262,1317,387,859,622])))))
private theorem test5979d13 : verify pool buyer (upper buyer) 5979 13 path5979d13=true := by decide +kernel
theorem proof5979d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5979 (2^13) :=
  NativeUpperPathAPI.sound inv fund test5979d13
private def path3931d12 : Tree := (.fork (.fork (.fork (.done [1275,1504,296,448])
(.done [832,1438,1483,448]))
(.done [1271,974,1058,629,62,16,1161]))
(.done [1271,1488,1483,1326,448]))
private theorem test3931d12 : verify pool buyer (upper buyer) 3931 12 path3931d12=true := by decide +kernel
theorem proof3931d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3931 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3931d12
private def path219d8 : Tree := (.done [1271,578,1413])
private theorem test219d8 : verify pool buyer (upper buyer) 219 8 path219d8=true := by decide +kernel
theorem proof219d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 219 (2^8) :=
  NativeUpperPathAPI.sound inv fund test219d8
private def path59d6 : Tree := (.done [1271,578,1413,622])
private theorem test59d6 : verify pool buyer (upper buyer) 59 6 path59d6=true := by decide +kernel
theorem proof59d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 59 (2^6) :=
  NativeUpperPathAPI.sound inv fund test59d6
private def path7d4 : Tree := (.fork (.fork (.fork (.done [832,1378,488,974,1284,1033,1161])
(.fork (.done [832,1378,1522,1218,684,1051])
(.fork (.done [832,1126])
(.done [832,1126,1052]))))
(.fork (.done [832,1126,966])
(.done [832,1126])))
(.fork (.fork (.fork (.done [832,1126,1488,473])
(.done [832,326,1115,1394,711,492,1205,1189]))
(.done [832,1126,966,1115,1394,925,598,492,1205,1189]))
(.done [832,1126,295,743,1279,429,1395,1026,492,1205,1189])))
private theorem test7d4 : verify pool buyer (upper buyer) 7 4 path7d4=true := by decide +kernel
theorem proof7d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^4) :=
  NativeUpperPathAPI.sound inv fund test7d4
end CollatzConjecture.ProfileFirst21Forest

namespace CollatzConjecture.ProfileFirst21Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open ProfileFirst21Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path15d4 : Tree := (.fork (.fork (.fork (.done [1212,505,1468])
(.fork (.done [314,442,203,1123,1205,1189])
(.done [832,1126,1050,265,1075])))
(.fork (.done [832,1378,1522,1115,1205,1189])
(.done [832,1126,1050,616,1149])))
(.fork (.done [832,1126,1052,1373])
(.fork (.done [832,816,1009,788,479])
(.done [832,326,505,1115,491,118,1123,1205,1189]))))
private theorem test15d4 : verify pool buyer (upper buyer) 15 4 path15d4=true := by decide +kernel
theorem proof15d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15 (2^4) :=
  NativeUpperPathAPI.sound inv fund test15d4
end CollatzConjecture.ProfileFirst21Forest
