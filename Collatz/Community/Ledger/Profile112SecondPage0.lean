import Collatz.Community.Ledger.Profile112SecondForms
namespace CollatzConjecture.Profile112SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d6 : Tree := (.fork (.fork (.fork (.fork (.done [1172,411,352,1131,1514,725,954,525])
(.fork (.done [210,479,289,954,525])
(.done [164,319,508,268,1337,1281,1319,501,1371])))
(.done [1096,220,1513,888,1558,574,954,525]))
(.done [303,689,864,663,1514,725,954,525]))
(.fork (.done [1410,289,842,1370,500,1600,438])
(.fork (.fork (.fork (.done [303,689,386,782,1412,1101,1390,978,1086,558])
(.done [983,1060,940,620,69,1094]))
(.fork (.done [1092,1660,1318])
(.done [724,1515,878,1069,990])))
(.fork (.done [1406,234,1123,1319,1293])
(.done [983,1334,431,1302,352,1131,1566,1,1565,326,694,558])))))
private theorem test0d6 : verify pool buyer (upper buyer) 0 6 path0d6=true := by decide +kernel
theorem proof0d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^6) :=
  NativeUpperPathAPI.sound inv fund test0d6
private def path32d6 : Tree := (.fork (.fork (.fork (.done [1092,1472,960,1326,380,1606,528,1400,841])
(.fork (.done [288,1274,102,621,728,1125,777,242,1515,1186,634,1002,463,1049])
(.fork (.done [1340,595,846,1532,1008,1086,339])
(.done [1092]))))
(.done [288,171,1513,1125,777,1326,380,954,525,933,528,1400,841]))
(.fork (.fork (.fork (.done [1410,289,1606,932])
(.done [1410,171,289,1606,932]))
(.done [1092]))
(.fork (.done [1410,289,1086,339])
(.done [1092,1472,960,724,1515,878,990]))))
private theorem test32d6 : verify pool buyer (upper buyer) 32 6 path32d6=true := by decide +kernel
theorem proof32d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 32 (2^6) :=
  NativeUpperPathAPI.sound inv fund test32d6
private def path16d5 : Tree := (.fork (.fork (.fork (.done [120,649,1277,1479,724,1515,1566,1,1565,1606,1371,843,1086,339,438])
(.fork (.done [1406,234,502,1238,245])
(.done [1202,1408,1326,805,502,1238,245])))
(.fork (.fork (.done [1410,171,873])
(.done [1298,857,1319,501,1371,1454,705,152,438]))
(.fork (.fork (.done [288,724,961,631,843])
(.done [982,303,689,736,289]))
(.done [982,303,689,736,1513,370,1664,1319,744,1371,843]))))
(.fork (.fork (.done [1092,1181,843,954,525])
(.done [1570,409,1387,1670,1007,724,1515,412,1601,501,1371]))
(.fork (.fork (.fork (.done [954,525])
(.done [286,1201,1124,1333,722,805,1238,828]))
(.done [1410,737,688,302,954,525]))
(.fork (.done [1092,1181,843,954,525])
(.done [954,525])))))
private theorem test16d5 : verify pool buyer (upper buyer) 16 5 path16d5=true := by decide +kernel
theorem proof16d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16 (2^5) :=
  NativeUpperPathAPI.sound inv fund test16d5
private def path8d5 : Tree := (.fork (.fork (.fork (.done [1564,0,1567,412,641])
(.done [485,493,741,338,1087,719,369]))
(.fork (.done [688,302,649,300,1277,1618,1670,575,842])
(.done [485,493,741])))
(.fork (.fork (.fork (.fork (.fork (.done [485,741,1454,701])
(.done [575,1086,701]))
(.done [575,1196,1376,1454,705,701]))
(.done [1606,745]))
(.fork (.fork (.done [1564,0,1567,412,584,1089])
(.done [1606,745]))
(.done [1606,745,501,1371,1454,166,641])))
(.fork (.fork (.fork (.done [1606,745,1318,843,1091,438])
(.done [1606,745,501,1371]))
(.fork (.done [316,451,961])
(.done [1606,745,501,1371,1454,701])))
(.done [1606,745]))))
private theorem test8d5 : verify pool buyer (upper buyer) 8 5 path8d5=true := by decide +kernel
theorem proof8d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8 (2^5) :=
  NativeUpperPathAPI.sound inv fund test8d5
private def path24d5 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [961,770])
(.fork (.done [982,649])
(.done [575,1454,705,42,166,851,1108,701])))
(.fork (.fork (.done [1297,1664])
(.done [1564,0,1567,878,15,738,469]))
(.done [1326,805,1051])))
(.done [1297,1664,1454,701]))
(.done [485,493,741,933,528,1400,841]))
(.done [485,493,741,438]))
(.fork (.done [485,493,741,1454,701])
(.fork (.done [1297,1664,1454,950,438])
(.done [485,493,741,1297,1664,1454,705,42,166]))))
private theorem test24d5 : verify pool buyer (upper buyer) 24 5 path24d5=true := by decide +kernel
theorem proof24d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 24 (2^5) :=
  NativeUpperPathAPI.sound inv fund test24d5
private def path4d9 : Tree := (.fork (.fork (.done [1098,121,982,303,689,1454,226,701])
(.fork (.done [1098,121,982,303,689,1454,927])
(.fork (.fork (.done [1098,121,485,331])
(.done [1098,121,1086,1040,1042,1546,37,108,438]))
(.fork (.done [1098,121,1086,438])
(.done [1098,121,1086,559,438])))))
(.fork (.done [1096,289,370,843,1086,60,43,152,946,161,167,1109])
(.done [1096,289,370,843,1086,60,43,152,946,161,167,927])))
private theorem test4d9 : verify pool buyer (upper buyer) 4 9 path4d9=true := by decide +kernel
theorem proof4d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^9) :=
  NativeUpperPathAPI.sound inv fund test4d9
private def path260d10 : Tree := (.fork (.fork (.done [982,303,689,1073,1454,161,167,438])
(.fork (.done [1096,289,1188,1356,438])
(.done [1410,940,1515,635,1187,1454,705,438])))
(.fork (.fork (.fork (.fork (.done [961,1086,1595,37,108,438])
(.done [1575,635,1187,1454,705,1361,701]))
(.fork (.done [1188,1356,471,438])
(.done [961,737,1073,1310,1454,705,438])))
(.fork (.done [1202,68,1515,635,1187,1454,705,1361,701])
(.done [486,163,1073,1454,705,152,946,438])))
(.fork (.done [1410,940,1515,635,1187,1454,705,1361,701])
(.done [1410,940,1515,635,1187,1454,705,152,946,438]))))
private theorem test260d10 : verify pool buyer (upper buyer) 260 10 path260d10=true := by decide +kernel
theorem proof260d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 260 (2^10) :=
  NativeUpperPathAPI.sound inv fund test260d10
private def path772d11 : Tree := (.fork (.fork (.done [780,1525,1073,1454,226,701])
(.fork (.fork (.done [1092,402,933,152,946,438])
(.done [204,319,1073,1454,226,438]))
(.fork (.done [1513,1086,559,900,1294,42,610])
(.fork (.done [961,152,946,161,1364])
(.done [1513,1086,1040,1546,36,108,438])))))
(.done [1096,289,1188,627,1352,1595,473,438]))
private theorem test772d11 : verify pool buyer (upper buyer) 772 11 path772d11=true := by decide +kernel
theorem proof772d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 772 (2^11) :=
  NativeUpperPathAPI.sound inv fund test772d11
private def path1796d11 : Tree := (.fork (.fork (.fork (.done [1096,289,1513,1515,1367,255])
(.done [1096,289,485,580,990,870,848,613,935,1493,255]))
(.done [450,317,776,1086,704,161,167,927]))
(.fork (.fork (.fork (.fork (.done [1513,1086,238,415,1041])
(.fork (.fork (.done [961,1086,42,1150,1109])
(.fork (.fork (.done [785,549,524,160,438])
(.done [1237,1195,933,331]))
(.done [1188,1356,711,1230])))
(.fork (.fork (.done [1188,1356,942,1423,438])
(.done [1513,1086,42,1150,166]))
(.done [1513,1086,60,711,1230]))))
(.done [1513,1086,1108,166,160,438]))
(.done [1481,1188,1356,1351,152,701]))
(.done [776,1146,1351,152,517,701])))
private theorem test1796d11 : verify pool buyer (upper buyer) 1796 11 path1796d11=true := by decide +kernel
theorem proof1796d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1796 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1796d11
end CollatzConjecture.Profile112SecondForest

namespace CollatzConjecture.Profile112SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path132d9 : Tree := (.fork (.done [1096,289,961,1664,1086,1108,42,1230])
(.fork (.fork (.fork (.fork (.done [1410,1297,1424,1367])
(.fork (.done [843,1086,1255,1492])
(.done [1096,737,1454,438])))
(.fork (.done [545,773,1086,43,704,438])
(.fork (.done [1202,63,1086,43,152,161])
(.done [1402,1292,513,827,1367]))))
(.fork (.fork (.done [1096,776,63,1091,652,331])
(.done [1096,776,63,1091]))
(.done [603,370,1236,1454,438])))
(.done [1096,289,370,1664,1086,1108,152,701])))
private theorem test132d9 : verify pool buyer (upper buyer) 132 9 path132d9=true := by decide +kernel
theorem proof132d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 132 (2^9) :=
  NativeUpperPathAPI.sound inv fund test132d9
private def path388d9 : Tree := (.fork (.fork (.fork (.done [1096,289,1297,1424,1367])
(.fork (.done [1202,1382,1408,954,525,1454,153,42,1230])
(.done [1402,115,1374,933,420,253,1254])))
(.fork (.fork (.done [1096,289,1297,1424,635,1187,1454,705,152,438])
(.done [1096,289,1297,1424,1367]))
(.done [1096,289,370,1664,1086,1350,42,1230])))
(.fork (.done [1096,289,1564,0,1567,1367])
(.fork (.fork (.done [1096,737,1454,166,160,701])
(.fork (.done [1410,690,724,1515,1367,1492])
(.fork (.done [1202,1382,68,1515,1367,1114])
(.done [1096,1086,559]))))
(.done [1406,1238,348,1319,1178,167,1109]))))
private theorem test388d9 : verify pool buyer (upper buyer) 388 9 path388d9=true := by decide +kernel
theorem proof388d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 388 (2^9) :=
  NativeUpperPathAPI.sound inv fund test388d9
private def path68d8 : Tree := (.fork (.fork (.done [485,1015,1143,1188,1356,438])
(.done [288,221,1513,725,1454,42,438]))
(.done [288,221,1513,725,1454,438]))
private theorem test68d8 : verify pool buyer (upper buyer) 68 8 path68d8=true := by decide +kernel
theorem proof68d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 68 (2^8) :=
  NativeUpperPathAPI.sound inv fund test68d8
private def path196d9 : Tree := (.fork (.fork (.fork (.done [288,221,1513,725,1454,42])
(.fork (.done [288,221,873,1086,238,473,438])
(.fork (.done [914,1133,1410,1086,1595,1148,560])
(.fork (.fork (.done [1606,35,1556])
(.fork (.done [646,444,471,838,282,438])
(.fork (.done [914,933])
(.done [1202,777,1633,1104]))))
(.done [1606,401])))))
(.done [288,221,1513,725,1454,438]))
(.fork (.fork (.fork (.done [914,1237,371,1454,438])
(.fork (.fork (.done [1606])
(.done [1092,932,1178,585]))
(.done [1092,1370,1156,25])))
(.done [1092,1350,1041]))
(.done [872,1513,725,1454,705,42])))
private theorem test196d9 : verify pool buyer (upper buyer) 196 9 path196d9=true := by decide +kernel
theorem proof196d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 196 (2^9) :=
  NativeUpperPathAPI.sound inv fund test196d9
private def path452d9 : Tree := (.fork (.done [288,221,1513,725,1454,438])
(.fork (.fork (.done [485,1293,1368,1605,421])
(.done [485,1293,1350,471,766,438]))
(.done [872,1513,725,1454,1109])))
private theorem test452d9 : verify pool buyer (upper buyer) 452 9 path452d9=true := by decide +kernel
theorem proof452d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 452 (2^9) :=
  NativeUpperPathAPI.sound inv fund test452d9
private def path36d7 : Tree := (.fork (.done [288,1097,1410,1454,705,438])
(.fork (.fork (.done [1410,485,438])
(.fork (.done [1410,370,756,843,1146,1351,1149,239])
(.done [1410,370,756,1146,1357,201,1587,1149,239])))
(.fork (.fork (.fork (.done [1410,370,1194,559,933])
(.fork (.done [1402,1259,933,934,612])
(.fork (.fork (.done [449,991])
(.done [1402,1259]))
(.done [1410,485,1454,701]))))
(.done [1410,69,961,559,438]))
(.fork (.fork (.done [1202,1382,1408,1326,1454,927])
(.done [1410,485,559,438]))
(.fork (.done [1410,69,1326,1648,1112,1230])
(.fork (.done [1410,485,559,438])
(.done [1410,450,317,1454,927])))))))
private theorem test36d7 : verify pool buyer (upper buyer) 36 7 path36d7=true := by decide +kernel
theorem proof36d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 36 (2^7) :=
  NativeUpperPathAPI.sound inv fund test36d7
private def path100d10 : Tree := (.fork (.done [1410,370,1236,1326,1454,705,438])
(.fork (.fork (.fork (.done [1410,381,1094,1326,1454,226,701])
(.fork (.done [1335,206,1454,705,166,641])
(.done [1410,1606,1157,613])))
(.fork (.fork (.done [1410,559,1350,459,1313,438])
(.fork (.done [185,1324,1319,1178,321])
(.done [1410,782,1454,161,641])))
(.fork (.fork (.done [1667,1326,1454,153,1361,850])
(.fork (.done [1667,1095,1146,734,75,786,212,438])
(.done [1667,1237,1319,482,359])))
(.done [1667,1408,1146,1357,329,282,438]))))
(.fork (.fork (.done [1410,1606,1157])
(.done [1410,381,816,329,282,438]))
(.done [1096,1125,777,1454,705,152,1457,166,641]))))
private theorem test100d10 : verify pool buyer (upper buyer) 100 10 path100d10=true := by decide +kernel
theorem proof100d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 100 (2^10) :=
  NativeUpperPathAPI.sound inv fund test100d10
private def path612d10 : Tree := (.fork (.fork (.done [1410,370,1236,1326,1454,153,438])
(.done [1410,370,1194,1325,816,329,282,438]))
(.fork (.fork (.fork (.fork (.done [185,1324,482,612])
(.done [1410,370,1194,1319,482,958,1493]))
(.fork (.done [1096,1146,1016,153,438])
(.done [1410,370,1600,584,641])))
(.fork (.done [1410,370,1236,1326,1454,705,152,438])
(.done [1202,1382,1326,1454,705,438])))
(.done [1410,370,1194,1319,1600,149,850])))
private theorem test612d10 : verify pool buyer (upper buyer) 612 10 path612d10=true := by decide +kernel
theorem proof612d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 612 (2^10) :=
  NativeUpperPathAPI.sound inv fund test612d10
private def path356d9 : Tree := (.fork (.done [914,184,1410,1454,705,438])
(.fork (.done [914,184,1410,427,1538,1351])
(.done [646,1616,1269,1324,1319,1370])))
private theorem test356d9 : verify pool buyer (upper buyer) 356 9 path356d9=true := by decide +kernel
theorem proof356d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 356 (2^9) :=
  NativeUpperPathAPI.sound inv fund test356d9
private def path228d8 : Tree := (.fork (.fork (.done [288,1097,1410,1454,705,438])
(.done [1410,370,1236,1326,1454,705,438]))
(.fork (.fork (.done [1410,370,1236,1326,524,84,584,438])
(.done [288,221,1513,69,961,1664,816,329,282,438]))
(.fork (.fork (.fork (.fork (.done [185,1025,736,1454,1360,1230])
(.done [1410,381,1300,193,524,84,584,1230]))
(.done [1410,381,62,1326,1454,166,1230]))
(.done [381,816,329,282,438]))
(.fork (.fork (.done [1202,1382,1408,1504,908,1199,1326,1454,166,1230])
(.done [424,431,1523,736,1454,166,1230]))
(.fork (.done [1564,1326,1454,705,850])
(.done [1410,381,842,1260,438]))))))
private theorem test228d8 : verify pool buyer (upper buyer) 228 8 path228d8=true := by decide +kernel
theorem proof228d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 228 (2^8) :=
  NativeUpperPathAPI.sound inv fund test228d8
private def path20d6 : Tree := (.fork (.fork (.done [1096,221,724,1476,1023,656,69,1326,1454,705,42,1361,701])
(.done [1096,221,724,1476,1023,656,69,1326,1454,705,927]))
(.fork (.fork (.fork (.fork (.done [983,638,767,735,1087,1454,438])
(.done [1410,940,1023,656,887,1319,1348,848,753,735,1087,1454,705,42,641]))
(.fork (.fork (.done [983,638,767,470,167,42,438])
(.done [983,427,456,1536,673,438]))
(.done [983,703,701])))
(.done [1096,289,638,1191,1087,1454,705,927]))
(.fork (.fork (.done [1096,289,1086,166])
(.done [1096,289,1454,705,42,166]))
(.done [1092,1318,1372,275,1000,1454,705,42,1361,701]))))
private theorem test20d6 : verify pool buyer (upper buyer) 20 6 path20d6=true := by decide +kernel
theorem proof20d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^6) :=
  NativeUpperPathAPI.sound inv fund test20d6
end CollatzConjecture.Profile112SecondForest

namespace CollatzConjecture.Profile112SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path52d6 : Tree := (.fork (.fork (.fork (.fork (.done [1202,1382,777,1086,43,152,516,701])
(.fork (.done [1092,1472])
(.done [485,1397,559,993,1350,438])))
(.fork (.fork (.done [381,444,1454,705,42,1361,1230])
(.done [1564,0,1567,1367,1114]))
(.done [1202,1382,1408,776,1454,705,42,1361,1363,570,927])))
(.fork (.fork (.done [1202,1382,1408,842])
(.fork (.done [288,559,993,735,701])
(.done [288,1454,705,701])))
(.done [983,450,317,370,1664,1319,843,1454,705,152,516,701])))
(.fork (.fork (.fork (.done [485,493,1397,1086])
(.done [288,873,1387,1670,69,1326,1086]))
(.done [485,583,1397,1370]))
(.fork (.fork (.done [381,444,805,1319,1370])
(.done [1564,776,1562,1560,97,654,1020,1086]))
(.done [381,444,1086,1361,701]))))
private theorem test52d6 : verify pool buyer (upper buyer) 52 6 path52d6=true := by decide +kernel
theorem proof52d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 52 (2^6) :=
  NativeUpperPathAPI.sound inv fund test52d6
private def path12d6 : Tree := (.fork (.fork (.fork (.done [1096,289,326,694,1352,438])
(.fork (.done [1096,289,326,694,1352,1087])
(.done [1096,289,1396,741])))
(.fork (.fork (.done [1096,289,326,1352,927])
(.done [1410,69,775,1020]))
(.done [1096,289,427,1538,1087])))
(.fork (.fork (.done [1096,289,427,1538,640,438])
(.fork (.done [1410,69,1086])
(.done [1410,1326,887,294,346,642,257])))
(.done [1096,289,370,1236,1182,276,50,1238,1086,438])))
private theorem test12d6 : verify pool buyer (upper buyer) 12 6 path12d6=true := by decide +kernel
theorem proof12d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^6) :=
  NativeUpperPathAPI.sound inv fund test12d6
private def path44d6 : Tree := (.fork (.fork (.fork (.done [1096,289,485,493,741,1454,705,42,927])
(.fork (.fork (.fork (.done [1410])
(.done [1410,1454,705,42,166,520,1111,1362,927]))
(.done [1410,1326]))
(.done [1092,1116,643])))
(.fork (.fork (.done [1410,737,485,741,1454,705,42,927])
(.fork (.done [1096,1454,705,950,585,438])
(.fork (.done [1410,221,873,961])
(.done [1092,1260,1263]))))
(.done [1092,1260])))
(.fork (.done [1096,289,485,493,741,1350,438])
(.done [1096,289,1564,0,1567,1367,307])))
private theorem test44d6 : verify pool buyer (upper buyer) 44 6 path44d6=true := by decide +kernel
theorem proof44d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 44 (2^6) :=
  NativeUpperPathAPI.sound inv fund test44d6
private def path28d6 : Tree := (.fork (.done [1564,0,1567,1367,307])
(.fork (.done [1564,0,1567,1367,652,273,933])
(.fork (.done [1564,0,1567,412,641])
(.done [1564,0,1567,1574,117,976,814,543,1210,1297,1664,842,1454,705,42,438]))))
private theorem test28d6 : verify pool buyer (upper buyer) 28 6 path28d6=true := by decide +kernel
theorem proof28d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28 (2^6) :=
  NativeUpperPathAPI.sound inv fund test28d6
private def path60d6 : Tree := (.fork (.fork (.fork (.fork (.done [485,493,1397,1454,705,42,166,641])
(.done [646,1300,965,69,1237,371,1297,1664,1319,272,653,307]))
(.done [646,1300,965,69,1237,371,427,1350,1087,842,1454,705,42,166,641]))
(.fork (.fork (.done [1564,0,1567,412,585,167,43,927])
(.done [69,1237,371,427,1350,167,43,438]))
(.fork (.done [485,493,1397,1454,705,42,166,1601,933,612])
(.fork (.done [1092])
(.fork (.done [288,627,1352,43,438])
(.done [1092,256,1656]))))))
(.fork (.done [381,1327,1237,371,1297,1664,1319,272])
(.fork (.fork (.done [646,1199,1237,371,427,1350,272])
(.done [485,493,1397,1454,705,42,166,641]))
(.fork (.fork (.done [1606,442,122,1157,1371,272])
(.done [288,1237,371,427,1350,272]))
(.done [288,1237,371,427,921,932,272])))))
private theorem test60d6 : verify pool buyer (upper buyer) 60 6 path60d6=true := by decide +kernel
theorem proof60d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 60 (2^6) :=
  NativeUpperPathAPI.sound inv fund test60d6
private def path2d6 : Tree := (.fork (.fork (.fork (.done [485,493,1293,991])
(.done [485,493,1293,559,735,1016,1087,954,525]))
(.fork (.done [381,1502,1501,723,574,1319,933,528,1400,841])
(.fork (.done [758,1197,574,1326,559])
(.done [381,1300,965,954,525]))))
(.fork (.done [485,493,741,990,1319,272])
(.fork (.done [1606,420])
(.fork (.done [1606,932])
(.fork (.done [954,525])
(.done [485,512]))))))
private theorem test2d6 : verify pool buyer (upper buyer) 2 6 path2d6=true := by decide +kernel
theorem proof2d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^6) :=
  NativeUpperPathAPI.sound inv fund test2d6
private def path34d8 : Tree := (.fork (.done [1146,766,558,439])
(.fork (.done [1146,766,166,1226,1360])
(.fork (.fork (.done [1606,420])
(.fork (.done [1606])
(.done [954,525,166,397])))
(.done [646,1327,1319,272]))))
private theorem test34d8 : verify pool buyer (upper buyer) 34 8 path34d8=true := by decide +kernel
theorem proof34d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 34 (2^8) :=
  NativeUpperPathAPI.sound inv fund test34d8
private def path162d10 : Tree := (.fork (.done [646,574,439])
(.fork (.fork (.fork (.done [646,574,559,306])
(.fork (.done [1606,1161,1046])
(.fork (.fork (.done [1402,463,1596,701])
(.done [381,933,528]))
(.fork (.done [381,933,958])
(.fork (.done [381,322,528])
(.done [381,1454,1596,1640,379,26,701]))))))
(.done [646,574,991,1454,226,701]))
(.fork (.done [646,574,1319,272,653])
(.fork (.fork (.done [1606,420,166,850,1231,712,397])
(.done [1606,420,735,226,701]))
(.fork (.done [1606,272])
(.done [1606,420,735]))))))
private theorem test162d10 : verify pool buyer (upper buyer) 162 10 path162d10=true := by decide +kernel
theorem proof162d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 162 (2^10) :=
  NativeUpperPathAPI.sound inv fund test162d10
private def path674d10 : Tree := (.fork (.fork (.done [1606,501,1371,1454,1360])
(.done [485,493,1293,559,767,1360]))
(.fork (.fork (.done [1606,766,43,704,1360])
(.fork (.done [381,965,1086,1017,1148,1360])
(.done [381,965,1091])))
(.done [485,493,1421,990,439])))
private theorem test674d10 : verify pool buyer (upper buyer) 674 10 path674d10=true := by decide +kernel
theorem proof674d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 674 (2^10) :=
  NativeUpperPathAPI.sound inv fund test674d10
private def path418d9 : Tree := (.fork (.fork (.done [1402,524,955,1091])
(.fork (.fork (.done [1606,420,1492])
(.fork (.done [1606,767])
(.done [1606,420])))
(.fork (.fork (.fork (.done [1402,1494,905])
(.fork (.done [485,493,741])
(.done [1402,420])))
(.done [1402,420,1492]))
(.fork (.fork (.done [1402,1454,1229,1360])
(.done [1402,420,1492]))
(.fork (.fork (.fork (.done [1402,420,1115,1652])
(.done [1402,420,1492]))
(.done [1402,1454,1229,1360]))
(.fork (.done [1402,1492])
(.done [1402,1454,42,166,850,1089])))))))
(.done [1402,1454,42]))
private theorem test418d9 : verify pool buyer (upper buyer) 418 9 path418d9=true := by decide +kernel
theorem proof418d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 418 (2^9) :=
  NativeUpperPathAPI.sound inv fund test418d9
end CollatzConjecture.Profile112SecondForest

namespace CollatzConjecture.Profile112SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile112SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path98d9 : Tree := (.fork (.fork (.fork (.fork (.done [1606,932,1454,1647])
(.fork (.fork (.fork (.done [1606,932,1454,226,1360])
(.fork (.done [760,1515,1367,652])
(.done [1091,67])))
(.fork (.done [420,1604])
(.done [420,1604,1554])))
(.fork (.done [1402,1259,1160,1600,585])
(.done [646,281,420,1604]))))
(.fork (.done [69,63,420,1604])
(.done [1606,932,1454,226,1360])))
(.fork (.done [1188,70,1356,1351,420,1604])
(.done [646,990,640,851,167])))
(.fork (.done [1606,932,1454,705,42])
(.done [1606,932,1370,500,272,306,652])))
private theorem test98d9 : verify pool buyer (upper buyer) 98 9 path98d9=true := by decide +kernel
theorem proof98d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 98 (2^9) :=
  NativeUpperPathAPI.sound inv fund test98d9
private def path354d9 : Tree := (.fork (.done [646,62,68,1319,272,306,652])
(.fork (.fork (.fork (.done [1092,1454,850,1231,712,1647])
(.fork (.done [1667,1511,990])
(.fork (.done [1606,932,440,701])
(.done [916,1514]))))
(.done [1606,932]))
(.done [1606])))
private theorem test354d9 : verify pool buyer (upper buyer) 354 9 path354d9=true := by decide +kernel
theorem proof354d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 354 (2^9) :=
  NativeUpperPathAPI.sound inv fund test354d9
private def path226d8 : Tree := (.done [485,512,990,439])
private theorem test226d8 : verify pool buyer (upper buyer) 226 8 path226d8=true := by decide +kernel
theorem proof226d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 226 (2^8) :=
  NativeUpperPathAPI.sound inv fund test226d8
private def path18d7 : Tree := (.fork (.done [1334,303,689,954,525,1454,705,42,166,850])
(.fork (.fork (.done [1606,932,1454,705,42,166,850])
(.fork (.fork (.done [628,1355,838,639,954,525,640,850])
(.done [628,1355,1350,850]))
(.fork (.done [1606,932,1600,1089])
(.done [628,1355,1350]))))
(.fork (.fork (.done [1028,1367,307,273,1600,641,524])
(.done [1606,640,1601,1257,954]))
(.fork (.fork (.fork (.fork (.done [1606,735,1351,1016,1087,954])
(.done [1011,1028,412,1089,1114]))
(.done [646,1507,954]))
(.done [1606,640]))
(.done [485,493,741,641,439,42,166,850])))))
private theorem test18d7 : verify pool buyer (upper buyer) 18 7 path18d7=true := by decide +kernel
theorem proof18d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18 (2^7) :=
  NativeUpperPathAPI.sound inv fund test18d7
private def path82d7 : Tree := (.fork (.fork (.done [1334,562,1570,446,737,954,525,439,42,166,850])
(.fork (.done [485,493,569,735,42,166,850])
(.fork (.done [485,493,569,1375,1454,161])
(.done [1606,1371,272,306,652,439,42,166,850]))))
(.done [646,1328,965,1513,575,1319,501,1371,1454,705,166,850]))
private theorem test82d7 : verify pool buyer (upper buyer) 82 7 path82d7=true := by decide +kernel
theorem proof82d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 82 (2^7) :=
  NativeUpperPathAPI.sound inv fund test82d7
private def path50d6 : Tree := (.done [954,525,1454,705,42,166,850])
private theorem test50d6 : verify pool buyer (upper buyer) 50 6 path50d6=true := by decide +kernel
theorem proof50d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 50 (2^6) :=
  NativeUpperPathAPI.sound inv fund test50d6
private def path10d9 : Tree := (.fork (.done [954,525,1454,161])
(.fork (.done [1086,704,157,950])
(.fork (.fork (.done [1086,166])
(.fork (.done [638,471,1313,161])
(.fork (.done [1086,850,1231,1647])
(.fork (.fork (.fork (.done [628,950])
(.done [1606,442,420]))
(.done [954,1601,1046]))
(.done [954,1601,1046,1463,179])))))
(.done [559,152,516,161]))))
private theorem test10d9 : verify pool buyer (upper buyer) 10 9 path10d9=true := by decide +kernel
theorem proof10d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10 (2^9) :=
  NativeUpperPathAPI.sound inv fund test10d9
private def path266d10 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1350,704,226,161])
(.fork (.done [646,704,157,950])
(.done [1073,1086,152,1250,161])))
(.done [833,1073,1086,1226,1360]))
(.fork (.fork (.fork (.fork (.fork (.done [646,1269,1372,272,956,333])
(.fork (.done [1402,1258,703,161])
(.done [1402,420,1045,1459])))
(.fork (.done [646,237,439])
(.done [1402,420,704,161])))
(.done [1073,1086,1226,1360]))
(.fork (.done [1073,1086,421,1554,1465,398])
(.done [1073,1410,439])))
(.done [1350,932,1454,157,950])))
(.done [646,1269,1411,1086,704,161]))
(.done [646,1269,220,1097,954,525,1454,705]))
private theorem test266d10 : verify pool buyer (upper buyer) 266 10 path266d10=true := by decide +kernel
theorem proof266d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 266 (2^10) :=
  NativeUpperPathAPI.sound inv fund test266d10
private def path778d12 : Tree := (.done [646,1269,1411,954,525,1454,705])
private theorem test778d12 : verify pool buyer (upper buyer) 778 12 path778d12=true := by decide +kernel
theorem proof778d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 778 (2^12) :=
  NativeUpperPathAPI.sound inv fund test778d12
private def path2826d14 : Tree := (.fork (.fork (.fork (.done [782,387,439,161])
(.fork (.fork (.done [596,141,1152,1553,91,1233])
(.fork (.done [485,1085,152,161])
(.done [485,471,342,161])))
(.fork (.fork (.done [596,141,1152,1553,91,1233])
(.done [1411,1086,704,1360]))
(.done [485,459]))))
(.done [1402,1600,851,708,22,161]))
(.done [485,990,439,1360]))
private theorem test2826d14 : verify pool buyer (upper buyer) 2826 14 path2826d14=true := by decide +kernel
theorem proof2826d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2826 (2^14) :=
  NativeUpperPathAPI.sound inv fund test2826d14
private def path11018d14 : Tree := (.fork (.done [646,1269,1411,1086,850,1231,397])
(.fork (.fork (.done [485,990,439,1360])
(.fork (.fork (.done [1402,1600])
(.done [485,113,1233]))
(.fork (.fork (.done [1402,1600,1252,161])
(.fork (.done [1402,1600])
(.done [485,113,1233])))
(.done [485,459,414,884,161]))))
(.fork (.done [1402,1600])
(.done [1606,1371,1554,1493,113,1233]))))
private theorem test11018d14 : verify pool buyer (upper buyer) 11018 14 path11018d14=true := by decide +kernel
theorem proof11018d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11018 (2^14) :=
  NativeUpperPathAPI.sound inv fund test11018d14
private def path6922d13 : Tree := (.fork (.fork (.done [485,1397,1086,152,161])
(.fork (.done [485,1397,991,1600])
(.fork (.fork (.done [596,141,1600,1108,161])
(.fork (.fork (.done [1402,152,1110,521])
(.done [264,550,439,1546,1594,161]))
(.fork (.done [79,1086,1045,1459])
(.fork (.done [485,1232,1491])
(.done [79,1086,850,1231,161])))))
(.fork (.done [1217,79,1086,704,792,1250,161])
(.done [1402,704,1455,1600,1363,1110,395,1459])))))
(.done [485,1397,439,1360]))
private theorem test6922d13 : verify pool buyer (upper buyer) 6922 13 path6922d13=true := by decide +kernel
theorem proof6922d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6922 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6922d13
private def path1802d11 : Tree := (.done [646,1269,220,1097,954,525,1454,161])
private theorem test1802d11 : verify pool buyer (upper buyer) 1802 11 path1802d11=true := by decide +kernel
theorem proof1802d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1802 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1802d11
private def path138d8 : Tree := (.fork (.fork (.fork (.done [485,493,1293,559])
(.done [485,493,1293,630,1260,703,701]))
(.fork (.done [1406,234,348,1319,272])
(.fork (.done [427,1538,734,767,1016,87,1452,696,339,1360])
(.done [1086]))))
(.fork (.done [979,1081,162,954,525,703,701])
(.fork (.fork (.done [1406,234,348,1319,501,1371,1454,701])
(.done [1026,1135,975,954,525,1454,950]))
(.fork (.fork (.fork (.fork (.done [628,767])
(.done [381,49,1398,1492,1555]))
(.fork (.done [1096,1454,950])
(.done [954,525,1454,701])))
(.fork (.done [1132,559])
(.done [954,525,1454,701])))
(.fork (.done [485,493,741])
(.done [782,1526,954,525,1454,950]))))))
private theorem test138d8 : verify pool buyer (upper buyer) 138 8 path138d8=true := by decide +kernel
theorem proof138d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 138 (2^8) :=
  NativeUpperPathAPI.sound inv fund test138d8
end CollatzConjecture.Profile112SecondForest
