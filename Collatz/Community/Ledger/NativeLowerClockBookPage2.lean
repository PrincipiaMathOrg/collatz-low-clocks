import Collatz.Community.Ledger.NativeLowerClockBookForms
namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path213d12 : Tree := (.fork (.done [634,1565,536,812,948,1527])
(.fork (.fork (.fork (.done [272,839,1560,442,1563])
(.done [272,839,1606,394]))
(.fork (.fork (.done [272,839,1606,727])
(.done [272,839,1560,1466]))
(.fork (.fork (.done [272,839,589,329,1532])
(.done [823]))
(.done [823,1537,394]))))
(.fork (.done [1490,1450,1606,394])
(.done [1490,1450,1473,1658,106,450]))))
private theorem test213d12 : verify pool buyer (upper buyer) 213 12 path213d12=true := by decide +kernel
theorem proof213d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 213 (2^12) :=
  NativeUpperPathAPI.sound inv fund test213d12
private def path2261d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [77,1706])
(.done [823,1109]))
(.done [271,1494,541,514]))
(.fork (.fork (.fork (.done [1439,1724])
(.done [1439,637,436,514]))
(.done [640,1130,1724,1155,9,751]))
(.done [838,1439,116,653,343])))
(.fork (.done [1680,1683,1606,948,1527])
(.fork (.fork (.fork (.done [872,1436,1727])
(.fork (.done [1656,751])
(.done [1025,343])))
(.done [872,1663,639,147,1763]))
(.done [884,1678,1447,1724]))))
(.done [634,1565]))
private theorem test2261d13 : verify pool buyer (upper buyer) 2261 13 path2261d13=true := by decide +kernel
theorem proof2261d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2261 (2^13) :=
  NativeUpperPathAPI.sound inv fund test2261d13
private def path6357d13 : Tree := (.fork (.done [1656])
(.fork (.done [1490,1450,1473,226])
(.done [1680,835,623,907,1439,821,299])))
private theorem test6357d13 : verify pool buyer (upper buyer) 6357 13 path6357d13=true := by decide +kernel
theorem proof6357d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6357 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6357d13
private def path1237d11 : Tree := (.fork (.done [1490,1450,1473,1254,727])
(.fork (.done [1632,1494,541,844,705,501,1435,948,1527])
(.fork (.done [1490,1482,1306,1692,1643])
(.done [1439,637]))))
private theorem test1237d11 : verify pool buyer (upper buyer) 1237 11 path1237d11=true := by decide +kernel
theorem proof1237d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1237 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1237d11
private def path725d10 : Tree := (.fork (.fork (.fork (.fork (.done [640,1162,1700])
(.done [1346,81,1324,1473]))
(.fork (.done [1680,686,776,784,1060,514])
(.fork (.done [779,219,1324,541])
(.done [640,1162,1658]))))
(.fork (.done [882,1672,1324,1473])
(.done [640,1162,1700])))
(.done [1490,1450,541,844,1645,1509,948,1527]))
private theorem test725d10 : verify pool buyer (upper buyer) 725 10 path725d10=true := by decide +kernel
theorem proof725d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 725 (2^10) :=
  NativeUpperPathAPI.sound inv fund test725d10
private def path469d9 : Tree := (.fork (.fork (.done [640,579,541,1599,309,174,845,1283,327,1183,948,1527])
(.done [640,1162,1559,566,1645,1509,1283,327,1183,948,1527]))
(.fork (.fork (.fork (.done [1082,1324,1473,226,1058])
(.fork (.done [1518,1561,1473,116,512,343])
(.done [1160,620,299])))
(.fork (.done [1490,541,646,1527])
(.fork (.done [823,1109,1729,821,299])
(.done [1186,1188]))))
(.fork (.done [783,1556,199,1473,472,286,670,590,1536])
(.fork (.done [172,71,1324,541,536,812,1338,650,1532])
(.fork (.done [1490,1473,226,1257,1611])
(.done [1490,1473,1410]))))))
private theorem test469d9 : verify pool buyer (upper buyer) 469 9 path469d9=true := by decide +kernel
theorem proof469d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 469 (2^9) :=
  NativeUpperPathAPI.sound inv fund test469d9
private def path53d8 : Tree := (.fork (.fork (.fork (.fork (.done [1490,456,607,1606,360,299])
(.done [956,1476,854,1109,1571,1608,299]))
(.done [1490,456,269,1364,1532]))
(.fork (.fork (.fork (.done [1490,1473,226])
(.done [1490,541,1701,824,11,83,1608,1338,1213]))
(.fork (.done [1451,522,74,269,1364,1532])
(.fork (.fork (.done [1215,287,473,821,299])
(.done [457,1534,665,1523]))
(.done [457,1473,226]))))
(.fork (.done [634,1337,98,1213])
(.done [1215,1406,287,473,1608,1338,1213]))))
(.fork (.done [1490,1275,1118,627,1141,644,1743,1686,135,1127,1466,818,1285])
(.fork (.fork (.done [882,1681,216,1665,1598,1282,1648,1183,818,1285])
(.fork (.done [1215,923,216])
(.done [922,1336,1023])))
(.done [1215,670,1536,1338,1213]))))
private theorem test53d8 : verify pool buyer (upper buyer) 53 8 path53d8=true := by decide +kernel
theorem proof53d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 53 (2^8) :=
  NativeUpperPathAPI.sound inv fund test53d8
private def path181d10 : Tree := (.fork (.fork (.done [270,1473,226,1058,1338,1213])
(.fork (.fork (.done [933,922])
(.done [933,922,239,918,85,1696,1648,1183,1213]))
(.done [1490,875,255,1598,728])))
(.fork (.done [1490,880,1299,1379,922,98,1184,588])
(.fork (.fork (.fork (.fork (.done [683,1598,728])
(.done [270,1560,1183,244,1249]))
(.fork (.done [172,932,238,545,433,1023])
(.done [270,1473,1154])))
(.done [764,1429,610,194,1473,226]))
(.fork (.done [1346,1235,624,687,1370])
(.fork (.done [172,784,1410,226])
(.fork (.done [172,784,620,299])
(.done [172,784,620,1231])))))))
private theorem test181d10 : verify pool buyer (upper buyer) 181 10 path181d10=true := by decide +kernel
theorem proof181d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 181 (2^10) :=
  NativeUpperPathAPI.sound inv fund test181d10
private def path693d10 : Tree := (.fork (.fork (.fork (.done [270,1473,1724,853])
(.fork (.done [956,1476,1284,819,1213])
(.done [1215,1536,299])))
(.done [270,1560,1648,1183,818,1285]))
(.fork (.fork (.done [1585,161,1209,1473,116])
(.done [933,922,1336,244,1604,1524]))
(.fork (.done [172,687,1370,209,1608,299])
(.fork (.fork (.fork (.done [172,922,1336,244,1524])
(.done [882,974,1473,116,1252,1532]))
(.done [407,1441,784,1608,1338,1190,1213]))
(.done [172,922,509,179])))))
private theorem test693d10 : verify pool buyer (upper buyer) 693 10 path693d10=true := by decide +kernel
theorem proof693d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 693 (2^10) :=
  NativeUpperPathAPI.sound inv fund test693d10
private def path437d9 : Tree := (.fork (.fork (.done [270,623,1133,217,922,1336,244,1524])
(.done [956,1476]))
(.fork (.done [956,1476,854])
(.fork (.done [956,1476])
(.fork (.done [1453,1779,1473,226,1058,574])
(.done [1453,1779,1473,226,176,574])))))
private theorem test437d9 : verify pool buyer (upper buyer) 437 9 path437d9=true := by decide +kernel
theorem proof437d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 437 (2^9) :=
  NativeUpperPathAPI.sound inv fund test437d9
private def path117d8 : Tree := (.fork (.fork (.fork (.fork (.done [823,1411])
(.fork (.done [882,1598,920,1523])
(.done [1473,729,451,856,1729])))
(.done [623,686,1278,1751,1595]))
(.fork (.done [623,1439,1067,784])
(.fork (.fork (.done [1308,239,1372])
(.done [1606,545,1023]))
(.done [1308,239]))))
(.fork (.done [541,1701,1278,1751,1595])
(.fork (.fork (.done [623,1133])
(.done [1528,1709,1524]))
(.done [623,1133,1372,94,1292]))))
private theorem test117d8 : verify pool buyer (upper buyer) 117 8 path117d8=true := by decide +kernel
theorem proof117d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 117 (2^8) :=
  NativeUpperPathAPI.sound inv fund test117d8
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path245d8 : Tree := (.fork (.fork (.fork (.fork (.done [623,686,901,1663])
(.done [1312,1465,1283,244,1249]))
(.fork (.done [1160,1068,203])
(.done [1606,1336,1184,588])))
(.fork (.fork (.done [1606,1336,1403,545,1023])
(.done [623,686,922,1338,33,506,1213]))
(.fork (.done [1560,1390,1602,1563,1184,588])
(.fork (.done [922])
(.done [623,128,1370,1109])))))
(.fork (.fork (.fork (.done [1473,1109])
(.fork (.done [623,756])
(.done [1560,1152,1466,1184,588])))
(.done [922]))
(.done [823,855])))
private theorem test245d8 : verify pool buyer (upper buyer) 245 8 path245d8=true := by decide +kernel
theorem proof245d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 245 (2^8) :=
  NativeUpperPathAPI.sound inv fund test245d8
private def path13d7 : Tree := (.fork (.done [459,1628,974,1483,1444,453,1325,407,687,1443,622,1473])
(.fork (.fork (.done [1515,540,1473])
(.done [459,1628,974,1483,992,1379,687,1443,622,1473]))
(.fork (.done [1483,456,888,1515,813,537,1698,540,1473])
(.done [1483,1444,124,81,1324,1473]))))
private theorem test13d7 : verify pool buyer (upper buyer) 13 7 path13d7=true := by decide +kernel
theorem proof13d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^7) :=
  NativeUpperPathAPI.sound inv fund test13d7
private def path77d8 : Tree := (.fork (.fork (.fork (.done [212,1483,1510,1358,337,845,1338,98,1213])
(.done [459,1628,974,1483,1444,81,1320,1620]))
(.fork (.done [1352,1491,172,1324,1706,287,473])
(.fork (.done [863,276,1439,898,1541,1613])
(.done [982,457,1491,172,1774]))))
(.fork (.done [195,1500,523,1510,1358,1695,1508,1644,308,1325,933,687])
(.fork (.done [195])
(.done [195,982,457,1491,1080,81,1324]))))
private theorem test77d8 : verify pool buyer (upper buyer) 77 8 path77d8=true := by decide +kernel
theorem proof77d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 77 (2^8) :=
  NativeUpperPathAPI.sound inv fund test77d8
private def path205d8 : Tree := (.fork (.fork (.fork (.done [1483,1450,541,1699,1701,1565,1536,1338,1213])
(.done [1483,1450,1706]))
(.fork (.done [132,736,788,1005,1480,530])
(.fork (.done [1706])
(.done [956,209]))))
(.fork (.fork (.fork (.fork (.done [1483,1491,172,933])
(.done [1483,992,551,1443,354,1265]))
(.done [1483,1491,658,1094,558,480,41]))
(.fork (.done [1483,1491,172,922,98,1182,1527])
(.done [1483,1450,788,1005])))
(.fork (.done [132,736,558,480,41])
(.done [1483,1491,172,933,216]))))
private theorem test205d8 : verify pool buyer (upper buyer) 205 8 path205d8=true := by decide +kernel
theorem proof205d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 205 (2^8) :=
  NativeUpperPathAPI.sound inv fund test205d8
private def path45d6 : Tree := (.fork (.fork (.fork (.done [1483,526,529,194,1410])
(.done [1483,1491,883,933,922,98,1213]))
(.fork (.done [1483,1510,1358,1695,720,919,1473])
(.done [1483,1510,1358,1695,1599])))
(.fork (.fork (.fork (.fork (.done [1215,1718,287,473,370,227])
(.done [956,854,186,42,753,370,227]))
(.done [783,1556,199,1700,1698,540,1473]))
(.done [1444,1325,933,687,1473]))
(.fork (.fork (.done [134,632,740,1636,1271,1352,630,977,539,1329,1483,689,81,933,687,541,1699,1701])
(.done [188,1483,1444,1035,81,933,687,541,1699,1701]))
(.fork (.fork (.done [689,81,1324,541,1699,1701])
(.fork (.done [1510,174,486,1472,541,1699,1701])
(.done [1482,564,541,1699,1701])))
(.fork (.done [956,1411,541,1699,1701])
(.done [1215,744,287,473,541,1599]))))))
private theorem test45d6 : verify pool buyer (upper buyer) 45 6 path45d6=true := by decide +kernel
theorem proof45d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 45 (2^6) :=
  NativeUpperPathAPI.sound inv fund test45d6
private def path29d9 : Tree := (.fork (.fork (.done [172,932,541,1705,801])
(.done [1322,1621,1321,1473]))
(.fork (.fork (.fork (.done [634,1337])
(.done [172,882,1473]))
(.fork (.fork (.fork (.done [172,1325,1473])
(.done [1483,267,1410]))
(.fork (.fork (.done [172,1325,1473])
(.done [634,1337]))
(.fork (.fork (.done [172,922,98,1128,1532])
(.done [172,1325,541,1182,1532]))
(.fork (.done [634,1337])
(.done [172,1325,1473])))))
(.done [172,922,545,1023,1719,246])))
(.fork (.done [1490,1450,1142,200,1473])
(.done [1322,760,1621,385,922,1337]))))
private theorem test29d9 : verify pool buyer (upper buyer) 29 9 path29d9=true := by decide +kernel
theorem proof29d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29 (2^9) :=
  NativeUpperPathAPI.sound inv fund test29d9
private def path285d9 : Tree := (.fork (.fork (.done [1749,1146,1232,932,1473])
(.done [1490,1450,1473]))
(.done [1749,1146,1322,1669,1706,1362,662,1705,801]))
private theorem test285d9 : verify pool buyer (upper buyer) 285 9 path285d9=true := by decide +kernel
theorem proof285d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 285 (2^9) :=
  NativeUpperPathAPI.sound inv fund test285d9
private def path157d8 : Tree := (.fork (.done [1490,1510,308,620,1256,227])
(.fork (.done [1490,1510,943,566,1645,1509])
(.fork (.done [1490,1510,308])
(.fork (.done [1490,1510,943,566,1594,1750,1279])
(.done [172,710,1139,933])))))
private theorem test157d8 : verify pool buyer (upper buyer) 157 8 path157d8=true := by decide +kernel
theorem proof157d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 157 (2^8) :=
  NativeUpperPathAPI.sound inv fund test157d8
private def path93d7 : Tree := (.done [172,933,687,128,1443,622,1473,226])
private theorem test93d7 : verify pool buyer (upper buyer) 93 7 path93d7=true := by decide +kernel
theorem proof93d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 93 (2^7) :=
  NativeUpperPathAPI.sound inv fund test93d7
private def path61d9 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1215,744])
(.done [1473,226]))
(.fork (.fork (.done [1606,341])
(.done [1329,226]))
(.done [1473,851])))
(.fork (.done [226,575])
(.done [226])))
(.fork (.done [1473,226,575])
(.done [1473,226])))
(.fork (.done [1473,226])
(.fork (.done [1473,1666,530,1071,620])
(.fork (.done [1774,550,620])
(.done [1706,1467,1183,542,1755,545,1023])))))
private theorem test61d9 : verify pool buyer (upper buyer) 61 9 path61d9=true := by decide +kernel
theorem proof61d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 61 (2^9) :=
  NativeUpperPathAPI.sound inv fund test61d9
private def path317d9 : Tree := (.fork (.fork (.fork (.fork (.done [172,1472,1606,341])
(.fork (.done [1490,1510,1358,989])
(.done [956,1476,854,186,1109])))
(.fork (.fork (.done [1490,1444,226,1404,341])
(.fork (.fork (.done [172,882,1706,1648,327,1527])
(.done [194,1706,545,1023]))
(.done [172,534,1404,341])))
(.done [911,1453,1606,545,1023])))
(.fork (.done [911,1453,1606,545,1023])
(.fork (.done [172,1472,1706,545,1023])
(.fork (.done [172,226,575,621,748,512])
(.done [172,1472,1706,1564,545,1023])))))
(.done [1430,416,619,1473,226]))
private theorem test317d9 : verify pool buyer (upper buyer) 317 9 path317d9=true := by decide +kernel
theorem proof317d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 317 (2^9) :=
  NativeUpperPathAPI.sound inv fund test317d9
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path189d8 : Tree := (.fork (.done [1490,1510,1358,308,226])
(.fork (.fork (.done [640,1162,1029,217,922,545,1023])
(.done [640,1162,1029,217,687,1474,1725]))
(.fork (.done [1215,744])
(.fork (.fork (.done [1473,226,343])
(.fork (.done [1706,1213])
(.done [172,922,545,1023])))
(.done [1473,226,575,1338,1213])))))
private theorem test189d8 : verify pool buyer (upper buyer) 189 8 path189d8=true := by decide +kernel
theorem proof189d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 189 (2^8) :=
  NativeUpperPathAPI.sound inv fund test189d8
private def path125d8 : Tree := (.fork (.done [541,1701,545,1023])
(.fork (.fork (.fork (.done [1706,1337,545,1023])
(.fork (.fork (.fork (.done [586,1758,1128,68,1532])
(.fork (.done [1473,922,545,1023])
(.done [1473,687,1026,654,65,755])))
(.done [967,1616,922,1023]))
(.done [541,1701])))
(.fork (.done [541,1701])
(.fork (.fork (.done [1473,1026,472,286,395,454,591,592,1536,1338,1314,1403,545,1023])
(.done [1534,423]))
(.done [1473,1026,620,670,592,1536,1338,1314,1403,545,1023]))))
(.fork (.fork (.fork (.done [1473,226,513,924,1108,1724])
(.done [352,755]))
(.fork (.done [1606,1337,545,1023])
(.done [352])))
(.done [541,1701]))))
private theorem test125d8 : verify pool buyer (upper buyer) 125 8 path125d8=true := by decide +kernel
theorem proof125d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 125 (2^8) :=
  NativeUpperPathAPI.sound inv fund test125d8
private def path253d8 : Tree := (.done [1490,1510,1358,308,226])
private theorem test253d8 : verify pool buyer (upper buyer) 253 8 path253d8=true := by decide +kernel
theorem proof253d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 253 (2^8) :=
  NativeUpperPathAPI.sound inv fund test253d8
private def path3d7 : Tree := (.fork (.fork (.done [687,415,1319,380,1549,1473])
(.done [956,209,1729,1061]))
(.fork (.fork (.done [687,415,129,1440,1377,1473])
(.fork (.done [956,1476,1539])
(.done [634,1653,1565])))
(.fork (.fork (.fork (.done [1332,1019,1149])
(.done [687,415,129,1440,1372]))
(.fork (.done [687,1134,932,1473])
(.done [1215,246])))
(.fork (.fork (.done [956,209,1195,1610,1367,227])
(.done [634,360,1610,1367,227]))
(.done [687,1134,932,901,1473])))))
private theorem test3d7 : verify pool buyer (upper buyer) 3 7 path3d7=true := by decide +kernel
theorem proof3d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^7) :=
  NativeUpperPathAPI.sound inv fund test3d7
private def path67d7 : Tree := (.fork (.fork (.done [687,415,623,1664,1265,1769,90,1067,1473])
(.fork (.done [634,544,1402,1213])
(.done [1706,378,571,287,473,1473])))
(.fork (.done [956,119,1539])
(.fork (.done [1428,765,1160,1292,109,1027,1473])
(.done [956,119,1539,1316,511,1610,141]))))
private theorem test67d7 : verify pool buyer (upper buyer) 67 7 path67d7=true := by decide +kernel
theorem proof67d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 67 (2^7) :=
  NativeUpperPathAPI.sound inv fund test67d7
private def path35d7 : Tree := (.fork (.fork (.fork (.done [687,415,623,1664,1265,1769,90,1731])
(.done [541,1514]))
(.fork (.done [916,1643,784,1062])
(.fork (.done [687,415,306,1027,1769,90,1731])
(.done [541,1514]))))
(.fork (.done [541,1514])
(.fork (.fork (.done [687,415,623,1664,1265,1026])
(.fork (.done [634,508,1536,1182,1709,1524])
(.done [541,1514,216,1028])))
(.fork (.done [687,1134,932,1160])
(.fork (.done [687,1134,472,246])
(.done [634,1653,1565]))))))
private theorem test35d7 : verify pool buyer (upper buyer) 35 7 path35d7=true := by decide +kernel
theorem proof35d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 35 (2^7) :=
  NativeUpperPathAPI.sound inv fund test35d7
private def path99d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [687,1134,216,1549,1217])
(.done [1706,800,1698,214,1463]))
(.done [938,1451,1482,1322,1666]))
(.fork (.fork (.done [687,415,129,530,677,860,1290])
(.done [1672]))
(.fork (.done [1706,243,1126])
(.done [1706,1394,774,1563,1286,1532]))))
(.fork (.done [916,1643,764,1429])
(.fork (.done [1332,1123,1507,334,1105,418,241,566,204,308,1128,504,1286,1532])
(.done [1518,1517,1389,1698,1128,504,1286,1532]))))
(.fork (.fork (.done [1706,1126,1026,108,679])
(.done [1706,1126,277,929]))
(.fork (.done [1706,1524])
(.fork (.done [687,415,129])
(.done [1706,1183,1124,1523])))))
private theorem test99d7 : verify pool buyer (upper buyer) 99 7 path99d7=true := by decide +kernel
theorem proof99d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 99 (2^7) :=
  NativeUpperPathAPI.sound inv fund test99d7
private def path19d7 : Tree := (.fork (.fork (.fork (.done [1706,1125,1182,327,1250,1473])
(.done [687,1441,1026,931,1373,1574,1073,1478,641,764,1429,1208,883,1473]))
(.fork (.done [883,1473])
(.done [1473])))
(.done [1706,442,1563,1182,1709,1524]))
private theorem test19d7 : verify pool buyer (upper buyer) 19 7 path19d7=true := by decide +kernel
theorem proof19d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 19 (2^7) :=
  NativeUpperPathAPI.sound inv fund test19d7
private def path83d10 : Tree := (.fork (.fork (.done [1215,544,1182,1709,1524])
(.fork (.fork (.done [1332,1769,90,1195])
(.done [956]))
(.fork (.done [553,1219,1490,846,1650,6,283])
(.done [620,1182,1648,1399,1709,1524]))))
(.done [553,1219,1490,1473]))
private theorem test83d10 : verify pool buyer (upper buyer) 83 10 path83d10=true := by decide +kernel
theorem proof83d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 83 (2^10) :=
  NativeUpperPathAPI.sound inv fund test83d10
private def path595d10 : Tree := (.fork (.fork (.fork (.done [883,1497,27,1483,1473])
(.done [1706,283]))
(.fork (.done [47,1439,1065,1025,1230,747,1256])
(.fork (.fork (.done [134,1591,1473])
(.done [1332,6,283]))
(.fork (.fork (.done [1332,317,1609,1473])
(.done [1706,283]))
(.fork (.fork (.done [1215,1653,1565,1256])
(.done [1706,1051,1561,620,1256]))
(.fork (.done [1332,317,1609,1473])
(.done [634,455])))))))
(.fork (.done [346,1451,1236,1473])
(.done [541,1508,1644,1396,1249])))
private theorem test595d10 : verify pool buyer (upper buyer) 595 10 path595d10=true := by decide +kernel
theorem proof595d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 595 (2^10) :=
  NativeUpperPathAPI.sound inv fund test595d10
private def path339d9 : Tree := (.fork (.done [519,1483,463,1351,1473])
(.fork (.done [1706,442,1563,1124,664,1709,1524])
(.done [956,1476])))
private theorem test339d9 : verify pool buyer (upper buyer) 339 9 path339d9=true := by decide +kernel
theorem proof339d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 339 (2^9) :=
  NativeUpperPathAPI.sound inv fund test339d9
private def path211d8 : Tree := (.fork (.done [1473])
(.done [1706,1125,1182,1709,1524]))
private theorem test211d8 : verify pool buyer (upper buyer) 211 8 path211d8=true := by decide +kernel
theorem proof211d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 211 (2^8) :=
  NativeUpperPathAPI.sound inv fund test211d8
private def path51d6 : Tree := (.fork (.fork (.fork (.done [634,30,1213])
(.done [1706,1466,1182,1468,283]))
(.done [1706,800,1599,30,1213]))
(.fork (.fork (.fork (.done [1215,246])
(.done [634,1565,1609,1473]))
(.done [1706,1125,1598,1698,1612,1540,182,1473]))
(.done [1706,243,1561,1473])))
private theorem test51d6 : verify pool buyer (upper buyer) 51 6 path51d6=true := by decide +kernel
theorem proof51d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 51 (2^6) :=
  NativeUpperPathAPI.sound inv fund test51d6
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path11d7 : Tree := (.fork (.fork (.done [884,1492,1490,1627,222,428,1744,1439,785,1127,1283,1709,1524,544,1402,1213])
(.fork (.fork (.fork (.done [1629,1747,1467,1709,1524,544,1402,1213])
(.done [687,415,129,623]))
(.done [152,1474,751,1411]))
(.fork (.done [687,415,129,1440,1467,1283,1709,1524,1194])
(.done [764,1429,1769,90,1731,1472]))))
(.fork (.fork (.fork (.fork (.done [634,1336,99,1213])
(.done [764,1429,558,480,1765]))
(.fork (.done [1494,1628,974,1332,239,1570,1765,1606,1336,99,1213])
(.done [1494,270,1171,1332,410,1241,1570,1765,1606,1336,99,1213])))
(.done [270,367,1624,1706,1125,1467,1599,1709,1524,650,1532]))
(.fork (.fork (.done [687,415,129,1334,892,239])
(.done [1168,1140,626,1275,1706,442,1563]))
(.done [764,1429,1275,1780,978,1146,558,480,1765]))))
private theorem test11d7 : verify pool buyer (upper buyer) 11 7 path11d7=true := by decide +kernel
theorem proof11d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^7) :=
  NativeUpperPathAPI.sound inv fund test11d7
private def path75d7 : Tree := (.fork (.fork (.fork (.fork (.done [687,415,1345,1474,1368,1411])
(.fork (.done [1440,1376])
(.done [558,480,41])))
(.done [823,1154,1411]))
(.done [823,1154,43,1109,1472]))
(.fork (.done [1682,974,1332,314,1643])
(.done [687,906,733,1376])))
private theorem test75d7 : verify pool buyer (upper buyer) 75 7 path75d7=true := by decide +kernel
theorem proof75d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 75 (2^7) :=
  NativeUpperPathAPI.sound inv fund test75d7
private def path43d6 : Tree := (.fork (.fork (.fork (.done [1484,81,1445,1450,790,739,1210,1088,271,1628,974,1706,1392,1602,1598,1472])
(.done [1138,1673,1706,243,1602,1709,1524,1467,1126]))
(.fork (.fork (.fork (.done [1140,626,1146,883])
(.done [922,1213]))
(.done [1138,1673,1706,1563,1467,1126]))
(.done [687,415,129,1440])))
(.fork (.done [687,415,129,1440])
(.fork (.done [1138,1673,916,1692,1643])
(.fork (.done [1215,744,246])
(.fork (.done [1037,837,193])
(.done [687,415,129,784,1438]))))))
private theorem test43d6 : verify pool buyer (upper buyer) 43 6 path43d6=true := by decide +kernel
theorem proof43d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 43 (2^6) :=
  NativeUpperPathAPI.sound inv fund test43d6
private def path27d5 : Tree := (.fork (.fork (.done [687,1134,1439,785,1473])
(.fork (.fork (.done [1439,785,1473])
(.done [687,415,623,354,1441,1439,785,1473]))
(.fork (.done [687,1134,680,1344,777,1378,1775,1439,785])
(.done [428,1744,1682,1140,626,1237,780,1688,1355,1482,1625,441,1439,785,1473]))))
(.fork (.fork (.done [687,415,623,1664,1265,1473])
(.fork (.done [634,341,544,1402,1315,1213])
(.fork (.done [271,974,1706,1563,1213])
(.done [1473]))))
(.fork (.fork (.done [634,1607,1473])
(.done [1483,463,1351,135,1332,1241,1473]))
(.done [687,415,623,1473]))))
private theorem test27d5 : verify pool buyer (upper buyer) 27 5 path27d5=true := by decide +kernel
theorem proof27d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 27 (2^5) :=
  NativeUpperPathAPI.sound inv fund test27d5
private def path7d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1215,670,227,1472])
(.done [710,1139,778,1777]))
(.fork (.done [634,1022,509,360,1562,1396,1282,1126])
(.done [428,1744,974,1749,1361,988,569,1695,1434,1562,1396,1282,1126])))
(.done []))
(.done [687,415]))
(.fork (.fork (.done [634,1022,1248,1397,327,1250])
(.done [634,1022,360,1472]))
(.fork (.done [687,415])
(.fork (.done [687,415,530,1161])
(.fork (.done [541,1701,1563,40,1472])
(.done []))))))
private theorem test7d6 : verify pool buyer (upper buyer) 7 6 path7d6=true := by decide +kernel
theorem proof7d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^6) :=
  NativeUpperPathAPI.sound inv fund test7d6
private def path39d6 : Tree := (.fork (.fork (.fork (.done [882,541,1463])
(.done [956,1371,1377,1441,1332,239,234,743]))
(.fork (.fork (.done [687,415,211,932,922,1213])
(.done [634,1022,1562,947,1280,919]))
(.done [1215,650,1532])))
(.fork (.fork (.fork (.done [922,1213])
(.done [764,1429,888,1515,540,1706,1392,1602,1563,546,1317,208,1371,277,1572]))
(.done [956,1371,277,1572]))
(.fork (.fork (.done [687,415,1621,1321,262,1005,922,1213])
(.fork (.done [634,360,1472])
(.done [922,1213])))
(.fork (.fork (.done [783,199,1177,1118,627,1141,1683,1582,565,1483,1510,467,1358,544,1213])
(.done [634,341,544,1213]))
(.done [764,1429,606,1224,616,457,1482,519,1451,1491,779,1138,711,541,1463])))))
private theorem test39d6 : verify pool buyer (upper buyer) 39 6 path39d6=true := by decide +kernel
theorem proof39d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 39 (2^6) :=
  NativeUpperPathAPI.sound inv fund test39d6
private def path23d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [687,623,1134,216,1028,1441])
(.done [634,360,227]))
(.done [687,226,918,1281,1461,887,1428,765,1160,865,531,494]))
(.fork (.done [956,209,1340,141])
(.done [1518,242,1707])))
(.fork (.fork (.done [1312,1465,229,1600,1562,1709,1524,1213])
(.done [956,209,1562,1704,1245,324,1599,1397,1709,1524,1213]))
(.fork (.fork (.done [1215,1213])
(.done [1160,1373,1439,785,202,1290]))
(.done [634,1213]))))
(.fork (.done [1771,122,1075,776,1345,681,216,1028,1441])
(.fork (.fork (.fork (.done [1332,1241,1515,54,1701,1397,949,1213])
(.done [554,278]))
(.fork (.done [882,1451,1144,1223])
(.done [1215,1213])))
(.done [687,415,623,1134,932,764,408,59,460,232]))))
private theorem test23d6 : verify pool buyer (upper buyer) 23 6 path23d6=true := by decide +kernel
theorem proof23d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 23 (2^6) :=
  NativeUpperPathAPI.sound inv fund test23d6
private def path55d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [1331,523,1482])
(.fork (.done [])
(.done [1706,243,1466,1213])))
(.done [1490,1352,1482]))
(.done [871,171]))
(.fork (.fork (.done [871,171,1483,522,143,399,265])
(.done [687,1775,764,1429,886,1460,477,1357]))
(.done [1095,835,1682,1140,626,979,1272])))
(.fork (.done [687,578,641,764,1429,886,1460,1491])
(.done [956,1657,764,1429,886,1460,1491])))
(.fork (.done [21,1004,400,1325,933,216,1028,1441])
(.fork (.done [634,1022,1607,238,1333])
(.done [1160,1071,1377,1441]))))
private theorem test55d6 : verify pool buyer (upper buyer) 55 6 path55d6=true := by decide +kernel
theorem proof55d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 55 (2^6) :=
  NativeUpperPathAPI.sound inv fund test55d6
private def path15d7 : Tree := (.fork (.fork (.fork (.done [1160,1066,1473])
(.fork (.done [634,1022,1336,1213])
(.done [1771])))
(.fork (.done [1160,784,1438,1376])
(.fork (.done [1160,784,1438,277,1473])
(.done [687,1134,216,970]))))
(.fork (.fork (.done [128])
(.done [1656,595,1371,1439,785,202,1419]))
(.fork (.done [634,1022,1182,1396,920,1466])
(.done [687,1134]))))
private theorem test15d7 : verify pool buyer (upper buyer) 15 7 path15d7=true := by decide +kernel
theorem proof15d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15 (2^7) :=
  NativeUpperPathAPI.sound inv fund test15d7
end CollatzConjecture.NativeLowerClockBookForest
