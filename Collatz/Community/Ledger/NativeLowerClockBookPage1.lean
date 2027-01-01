import Collatz.Community.Ledger.NativeLowerClockBookForms
namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path49d8 : Tree := (.fork (.fork (.fork (.fork (.done [902,1309,640,1574])
(.done [956,1371,1026,108]))
(.fork (.fork (.done [956,1371,1026,108])
(.done [834,216,1473]))
(.fork (.done [834,883,1473,867,108])
(.done [834,883,1473,1537,1564,1652,1022,60,1213]))))
(.fork (.done [1274,1270,1147,1491,883,1473,116,924])
(.fork (.done [902,1309,216,1133,969,191])
(.done [648,1529,183,963,1613]))))
(.fork (.fork (.done [534,156,1103,1481,687,128,1440,1618])
(.done [956,854,822,640,1738,707,1574]))
(.fork (.done [1215,1192,744,1536,1472,687])
(.done [897,948,1527]))))
private theorem test49d8 : verify pool buyer (upper buyer) 49 8 path49d8=true := by decide +kernel
theorem proof49d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 49 (2^8) :=
  NativeUpperPathAPI.sound inv fund test49d8
private def path177d8 : Tree := (.fork (.fork (.done [1332,239,1598,1698,1396,1709,1524])
(.done [897,844,158,501,1435,1699,1599]))
(.fork (.fork (.done [534,1122,1432,1491,764,1429,1606,1022,544,1402,650,669,1532])
(.fork (.done [1127,1125,1467,1523])
(.done [1606,545,1023,360])))
(.fork (.fork (.done [1332,239,361,1022,544,650,1532])
(.done [1332,239,1598,1698,650,1532]))
(.done [1459,631,1748,1452,975,922,650,1532]))))
private theorem test177d8 : verify pool buyer (upper buyer) 177 8 path177d8=true := by decide +kernel
theorem proof177d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 177 (2^8) :=
  NativeUpperPathAPI.sound inv fund test177d8
private def path113d7 : Tree := (.fork (.fork (.fork (.fork (.done [1483,1491,933,623,1706,1709,1524])
(.done [1483,1491,687,128]))
(.done [1483,1491,640,1738,707,1574,1027]))
(.fork (.fork (.done [1483,1491,922,1213])
(.done [1483,456,617,1225,1436,1727,1412,13,577,1026]))
(.done [1483,1510,467,1358,1645,1509,1705,801,1337,1022,544,1402,1213])))
(.fork (.fork (.done [902,1309,1771])
(.fork (.fork (.done [1332,484,1641])
(.done [1771,623,541,215,1438]))
(.done [1771,623])))
(.fork (.done [1332,239,1435,1698,1402,1213])
(.done [1483,456,617,1225,1428,765,1320,1620]))))
private theorem test113d7 : verify pool buyer (upper buyer) 113 7 path113d7=true := by decide +kernel
theorem proof113d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 113 (2^7) :=
  NativeUpperPathAPI.sound inv fund test113d7
private def path9d7 : Tree := (.fork (.fork (.done [634,1653,1565,287,473])
(.fork (.fork (.done [634,1536,1707,623])
(.done [634,360,1707,1525,1708,1283,1181,1397,1183,1229,1213]))
(.done [634,360,1257,621])))
(.fork (.fork (.fork (.done [956,209,472,286,1564,1652,360,1338,1213])
(.done [634,1707]))
(.fork (.done [1774,1706,1652,360,1338,1213])
(.fork (.done [1483,1450,1206,1426])
(.done [1774,1007]))))
(.fork (.fork (.fork (.fork (.done [634,1707])
(.done [1483,526,130,996,985,194]))
(.done [1578,900,1325,407,496,4]))
(.done [1578,388,833,1078,1771,1110,1618]))
(.fork (.done [1332,1241,535])
(.done [1518,242,1257,621,203,1343,1572])))))
private theorem test9d7 : verify pool buyer (upper buyer) 9 7 path9d7=true := by decide +kernel
theorem proof9d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^7) :=
  NativeUpperPathAPI.sound inv fund test9d7
private def path73d7 : Tree := (.fork (.fork (.done [634,360,1338,1213])
(.fork (.fork (.done [634,1402,1213])
(.fork (.done [1306,1241,1128,296,163,615])
(.done [634,287,473])))
(.done [634,1652,360,1338,1715,1213])))
(.fork (.done [634,1565,287,473])
(.fork (.fork (.done [634,360,1338,1213])
(.done [634,360,1256,1128,296,163,615]))
(.fork (.fork (.done [1483,1449,3,623,686])
(.fork (.done [1483,1449,3])
(.done [799,1101,535,1706,445,1213])))
(.fork (.done [956,1371])
(.done [808,1455,933]))))))
private theorem test73d7 : verify pool buyer (upper buyer) 73 7 path73d7=true := by decide +kernel
theorem proof73d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 73 (2^7) :=
  NativeUpperPathAPI.sound inv fund test73d7
private def path41d8 : Tree := (.fork (.fork (.done [1483,1450,1160,784])
(.fork (.done [1483,1450,1160,824,83])
(.fork (.done [1444,1005,1473,116,1257,621])
(.done [1483,1450,1160,202,1069]))))
(.fork (.fork (.fork (.fork (.done [1352,1748,1160,784,1062,859,1108,1411])
(.done [1352,1748,1774]))
(.done [1483,1380,1113,1005,1706,97,1125,948,1527]))
(.fork (.done [1352,1748,1160,784,1438,1370,209])
(.done [1352,1748,1160,784,82,825])))
(.fork (.fork (.fork (.done [1483,627,1141])
(.done [1160,620,1231]))
(.done [1483,526,72,619]))
(.done [634,1607,1127,1183,948,1527]))))
private theorem test41d8 : verify pool buyer (upper buyer) 41 8 path41d8=true := by decide +kernel
theorem proof41d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 41 (2^8) :=
  NativeUpperPathAPI.sound inv fund test41d8
private def path169d8 : Tree := (.fork (.fork (.done [634,1607,1473,1411,824,83])
(.fork (.done [634,1607,183,1613])
(.done [634,1607,1473,1411,472,286,1128,1213])))
(.done [634,1565,1336,1607,1706,97,1125,948,1527]))
private theorem test169d8 : verify pool buyer (upper buyer) 169 8 path169d8=true := by decide +kernel
theorem proof169d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 169 (2^8) :=
  NativeUpperPathAPI.sound inv fund test169d8
private def path105d10 : Tree := (.fork (.fork (.done [771,627,1141,933,922,1337])
(.fork (.done [1215,1056,246])
(.fork (.done [627,1141,172,922,1128,1213])
(.done [627,1141,172,922,1337,1338,1213]))))
(.fork (.done [1215,1056,246])
(.fork (.done [956])
(.fork (.done [956,1336,1128,257,1055,615])
(.fork (.fork (.done [956,1571,514])
(.done [1760,1157]))
(.done [634,1653,1001]))))))
private theorem test105d10 : verify pool buyer (upper buyer) 105 10 path105d10=true := by decide +kernel
theorem proof105d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 105 (2^10) :=
  NativeUpperPathAPI.sound inv fund test105d10
private def path617d10 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1036,391,824,728])
(.done [634,1536,1336,1402,98,423]))
(.fork (.done [1036,788,1771,1436,1727])
(.done [564,1094,391,1195,1257,574])))
(.fork (.done [634,1653,1565,227,116,1257,574])
(.done [1483,689,1485,824,728])))
(.fork (.done [1483,1380,1113,1771,1436,1727])
(.fork (.fork (.fork (.done [956,1472,202,639])
(.done [1215,246]))
(.done [1332,225,239,309,1435]))
(.fork (.done [1518,1435,1402,1213])
(.fork (.fork (.done [1518,242,1435,1654,574])
(.done [1518,242,1435,545,60,115,1213]))
(.fork (.done [956,728])
(.done [634,1607,1473])))))))
(.done [634,1337]))
private theorem test617d10 : verify pool buyer (upper buyer) 617 10 path617d10=true := by decide +kernel
theorem proof617d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 617 (2^10) :=
  NativeUpperPathAPI.sound inv fund test617d10
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path361d12 : Tree := (.fork (.fork (.done [634,1707,472,286,1564,1717])
(.fork (.fork (.fork (.fork (.done [1491,1338,1213])
(.done [634,243,1213]))
(.done [689,1485,1473]))
(.fork (.fork (.fork (.done [689,1485,824,146])
(.fork (.done [792,1022,395,454,570,246])
(.done [689,1485,1570,28,926])))
(.done [1146,1473]))
(.fork (.done [1748,238,395,454,570,246])
(.fork (.done [689,1485,1473])
(.done [689,1485,821,1231])))))
(.fork (.fork (.done [956,1539,728])
(.done [634,1252,292,1052,1532]))
(.done [689,1485,1473]))))
(.done [634,1337,1537,246]))
private theorem test361d12 : verify pool buyer (upper buyer) 361 12 path361d12=true := by decide +kernel
theorem proof361d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 361 (2^12) :=
  NativeUpperPathAPI.sound inv fund test361d12
private def path2409d12 : Tree := (.fork (.fork (.fork (.done [1450,764,1429,824,146])
(.fork (.fork (.done [634,1337,1022,1402,1213])
(.done [634,294,37,669,1532]))
(.done [456,888,1764,28,926])))
(.done [634,1337,1537,246]))
(.done [689,1485,1473]))
private theorem test2409d12 : verify pool buyer (upper buyer) 2409 12 path2409d12=true := by decide +kernel
theorem proof2409d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2409 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2409d12
private def path1385d11 : Tree := (.fork (.fork (.fork (.done [1450,933,472,286,1722,246])
(.done [1450,309]))
(.fork (.done [634,1337,1338,1714,1213])
(.done [1450,933,824,83,636])))
(.done [634,246]))
private theorem test1385d11 : verify pool buyer (upper buyer) 1385 11 path1385d11=true := by decide +kernel
theorem proof1385d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1385 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1385d11
private def path873d10 : Tree := (.done [1380,1113,1485,623,686,922,1337])
private theorem test873d10 : verify pool buyer (upper buyer) 873 10 path873d10=true := by decide +kernel
theorem proof873d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 873 (2^10) :=
  NativeUpperPathAPI.sound inv fund test873d10
private def path233d8 : Tree := (.fork (.done [634,1565,287,473,620,1256,117,1472,217,922,1337])
(.fork (.fork (.fork (.done [1483,992,551,216,1436,1727,446,1539,728])
(.done [956,1476,750,167]))
(.fork (.done [634,1001])
(.fork (.fork (.done [634,1607,1706,243])
(.done [521,239,784,1438,1614,1543]))
(.fork (.done [956,1476,750,167])
(.fork (.done [1352,498,393,752,1109,446,1539,728])
(.done [956,1371,1372]))))))
(.fork (.fork (.done [1380,1113,216,1706,1339])
(.done [634,1339,239,1060,1658,857]))
(.done [1380,1113,922,1339,750,167]))))
private theorem test233d8 : verify pool buyer (upper buyer) 233 8 path233d8=true := by decide +kernel
theorem proof233d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 233 (2^8) :=
  NativeUpperPathAPI.sound inv fund test233d8
private def path25d7 : Tree := (.fork (.fork (.fork (.done [634,341])
(.fork (.done [634,360,1256])
(.done [956])))
(.fork (.done [956])
(.fork (.done [634,1607,183,472,286])
(.done [634,1607,1436,1727,1571,472,286]))))
(.fork (.fork (.fork (.done [1518,1517,1389,946,1707,1606,1565,287,473])
(.done [1332,239,535,1770,687,128,551,1775,640,492,344,1290,1606,1565,298,1338,30,1213]))
(.done [902,797,585,239,535,1336,1128,1707,1606,1565,298,1338,30,1213]))
(.done [902,797,585,239,535,1606,544,1023,1536,1338,30,1213])))
private theorem test25d7 : verify pool buyer (upper buyer) 25 7 path25d7=true := by decide +kernel
theorem proof25d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^7) :=
  NativeUpperPathAPI.sound inv fund test25d7
private def path89d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [1518,242,1707,1606,544,1023])
(.done [956,1476,1254,727]))
(.done [1380,129,686,922,1337]))
(.fork (.fork (.fork (.done [1518,242,238])
(.done [1380,922,1337]))
(.fork (.done [1380,216,1263,1376,581,424])
(.fork (.done [1491,238])
(.done [1491,1707]))))
(.done [1482,195,1707,1473,1254,727])))
(.done [1518,242]))
(.done [1518,242,1653,341]))
(.done [1518,242,1129,1337]))
private theorem test89d7 : verify pool buyer (upper buyer) 89 7 path89d7=true := by decide +kernel
theorem proof89d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 89 (2^7) :=
  NativeUpperPathAPI.sound inv fund test89d7
private def path57d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1215,246])
(.done [956,1476,434]))
(.fork (.done [1518,242,1570])
(.fork (.done [1491,309,943,250])
(.done [956,1476,434]))))
(.fork (.done [1215,246])
(.fork (.fork (.fork (.done [1482,172,1324,1522,1466,948,1527])
(.done [1482,172,1324,309,1697,1701,948,1527]))
(.done [1518,242,947,1283,948,1527]))
(.fork (.done [1518,242,468,1752,1048,158,501,948,1527])
(.done [956,1371,558,480])))))
(.fork (.done [1450,172,1324,541,905,1701,948,1527])
(.done [956,1371,1769,620,177,227,1472,541,905,1701,948,1527])))
(.fork (.done [1215,1536,621,1707,1606,1653,1565])
(.fork (.done [634,341])
(.done [956,1476,434]))))
private theorem test57d7 : verify pool buyer (upper buyer) 57 7 path57d7=true := by decide +kernel
theorem proof57d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 57 (2^7) :=
  NativeUpperPathAPI.sound inv fund test57d7
private def path121d7 : Tree := (.done [634,1607,1473,116])
private theorem test121d7 : verify pool buyer (upper buyer) 121 7 path121d7=true := by decide +kernel
theorem proof121d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 121 (2^7) :=
  NativeUpperPathAPI.sound inv fund test121d7
private def path5d7 : Tree := (.fork (.done [1490,1450,1706,1466,1182,1527])
(.fork (.fork (.fork (.done [1490,1444,900,933,922,1023])
(.fork (.fork (.fork (.done [1490,1482,1706,800,502,1466,1182,1527])
(.done [1215,923,1560,1395,1563,1182,1527]))
(.fork (.done [1490,623,1663,1724])
(.done [1490,1482,1606])))
(.done [1490,1482,1706,1182,1527])))
(.fork (.done [1215,1607,1706,1467,1524])
(.done [1215,1607,1473,1724])))
(.fork (.done [1490,1444,1007,922,1023])
(.done [956,1476,226,176]))))
private theorem test5d7 : verify pool buyer (upper buyer) 5 7 path5d7=true := by decide +kernel
theorem proof5d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^7) :=
  NativeUpperPathAPI.sound inv fund test5d7
private def path69d9 : Tree := (.fork (.fork (.fork (.fork (.done [1528,1709,1524])
(.fork (.done [1346,1235,922,545,1023])
(.done [1706,545,1023])))
(.fork (.fork (.done [1346,1235,922,509,179])
(.done [1490,1482,1560,921,1527]))
(.done [1490,1444,472,286,670])))
(.done [1490,1482,541,1182,1709,1524]))
(.done [1215,1718,670,1564,509,179]))
private theorem test69d9 : verify pool buyer (upper buyer) 69 9 path69d9=true := by decide +kernel
theorem proof69d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 69 (2^9) :=
  NativeUpperPathAPI.sound inv fund test69d9
private def path325d10 : Tree := (.fork (.fork (.fork (.fork (.done [1026,1316,1059,177,575,1408])
(.done [634,1565,1723,395]))
(.fork (.done [634,1565,1404,341])
(.done [1026,1472,541,646,471,1527])))
(.done [1215,1718,670,1564,509,179]))
(.fork (.done [1490,1482,1473,1282,1466,646,471,1527])
(.fork (.done [1026,472,286,670,1564,509,179])
(.done [1451,1482,541,646,1527]))))
private theorem test325d10 : verify pool buyer (upper buyer) 325 10 path325d10=true := by decide +kernel
theorem proof325d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 325 (2^10) :=
  NativeUpperPathAPI.sound inv fund test325d10
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path837d10 : Tree := (.fork (.done [1451,1482,1312,1600,472,286,670,1564,509,179])
(.fork (.fork (.done [1346,1235,922])
(.fork (.done [1482,1473,1654,1611])
(.done [1482,1473,925])))
(.fork (.fork (.fork (.fork (.fork (.done [1346,1235,922])
(.done [1656,575]))
(.fork (.fork (.done [922,650,1532])
(.done [1482,846,1650,646,471,1527]))
(.done [1482,1528,1183,1336,259,1188])))
(.fork (.done [1656,209,1410,575])
(.done [586,1758])))
(.fork (.done [1346,1235,901,1410,575])
(.done [1346,1235,922])))
(.fork (.done [1346,1235,922])
(.fork (.done [1204,105,1764,45,802,301,575])
(.done [1346,1235,922,575]))))))
private theorem test837d10 : verify pool buyer (upper buyer) 837 10 path837d10=true := by decide +kernel
theorem proof837d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 837 (2^10) :=
  NativeUpperPathAPI.sound inv fund test837d10
private def path197d9 : Tree := (.fork (.done [956,1476,1472,1251,326,1709,1524])
(.fork (.fork (.fork (.done [805,1548,1574,1295,145,646,1527])
(.done [956,1476,1472,1706,646,1527]))
(.fork (.fork (.done [956,209,925,1366])
(.done [956,1476,1472,1606,1022,544,1252,1532]))
(.fork (.done [310,900,922])
(.done [640,1162,145,646,1527]))))
(.fork (.done [1490,1274,1706,646,1527])
(.done [1490,1274,541,1600,145,646,1527]))))
private theorem test197d9 : verify pool buyer (upper buyer) 197 9 path197d9=true := by decide +kernel
theorem proof197d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 197 (2^9) :=
  NativeUpperPathAPI.sound inv fund test197d9
private def path453d10 : Tree := (.done [956,1476,1472,1606,897,250,646,471,1527])
private theorem test453d10 : verify pool buyer (upper buyer) 453 10 path453d10=true := by decide +kernel
theorem proof453d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 453 (2^10) :=
  NativeUpperPathAPI.sound inv fund test453d10
private def path965d11 : Tree := (.done [1656,1476,1472,1706,1709,1524])
private theorem test965d11 : verify pool buyer (upper buyer) 965 11 path965d11=true := by decide +kernel
theorem proof965d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 965 (2^11) :=
  NativeUpperPathAPI.sound inv fund test965d11
private def path1989d12 : Tree := (.done [956,1476,1472,1251,1527])
private theorem test1989d12 : verify pool buyer (upper buyer) 1989 12 path1989d12=true := by decide +kernel
theorem proof1989d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1989 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1989d12
private def path4037d14 : Tree := (.fork (.fork (.fork (.fork (.done [634,445,1715,24,1188])
(.done [194,274,165,1188]))
(.done [194,1606,1022,544,1184,16,1532]))
(.fork (.done [876,267,274,165,1188])
(.done [902,49,1466,646,1527])))
(.fork (.fork (.done [194,1251,326,1469,420,1710,1532])
(.done [1160,276,620,1611,317]))
(.done [648,667,1532])))
private theorem test4037d14 : verify pool buyer (upper buyer) 4037 14 path4037d14=true := by decide +kernel
theorem proof4037d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4037 (2^14) :=
  NativeUpperPathAPI.sound inv fund test4037d14
private def path12229d14 : Tree := (.fork (.fork (.fork (.done [1656,1411,1608])
(.done [1656,1411,620,1611,726,572]))
(.fork (.done [878,304,541,1129,1252,505,1532])
(.fork (.done [1656,1411,1608])
(.done [1215,1721,1536]))))
(.fork (.fork (.fork (.done [1332,1465,1398,1649,1527])
(.done [194,1251,326,1398,1649,1527]))
(.done [1450,1749,541,1527]))
(.done [1656,1411,1608])))
private theorem test12229d14 : verify pool buyer (upper buyer) 12229 14 path12229d14=true := by decide +kernel
theorem proof12229d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12229 (2^14) :=
  NativeUpperPathAPI.sound inv fund test12229d14
private def path8133d14 : Tree := (.fork (.done [956,1476,1282,1527])
(.fork (.fork (.fork (.fork (.done [1186,849,1128,294,1532])
(.fork (.done [110,1027,1316])
(.done [1656,670])))
(.fork (.done [783,767,1316])
(.done [180,670,394,1722])))
(.done [351,1528,1527]))
(.done [956,1476,1366,1611,298])))
private theorem test8133d14 : verify pool buyer (upper buyer) 8133 14 path8133d14=true := by decide +kernel
theorem proof8133d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8133 (2^14) :=
  NativeUpperPathAPI.sound inv fund test8133d14
private def path16325d19 : Tree := (.fork (.done [524,1706,22,331])
(.fork (.fork (.done [634,179])
(.fork (.fork (.fork (.fork (.fork (.fork (.done [607,227,543,421,1527])
(.done [689,1520,1527]))
(.done [607,227,1711,1527]))
(.done [878,1534,1213]))
(.done [768,545,953,1717]))
(.done [524,1251,1527]))
(.done [1186,256,650,505,1532])))
(.done [524,1528,814,1527])))
private theorem test16325d19 : verify pool buyer (upper buyer) 16325 19 path16325d19=true := by decide +kernel
theorem proof16325d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16325 (2^19) :=
  NativeUpperPathAPI.sound inv fund test16325d19
private def path278469d19 : Tree := (.fork (.fork (.done [956,22,331])
(.fork (.fork (.fork (.done [1433,257,1400,1532])
(.done [902,322,1711,1527]))
(.done [876,1599,282,816,1527]))
(.fork (.done [956,1719,246])
(.fork (.done [1332,1646,1527])
(.done [1560,421,1527])))))
(.done [607,313,1528,814,1527]))
private theorem test278469d19 : verify pool buyer (upper buyer) 278469 19 path278469d19=true := by decide +kernel
theorem proof278469d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 278469 (2^19) :=
  NativeUpperPathAPI.sound inv fund test278469d19
private def path147397d18 : Tree := (.fork (.done [1332,1183,22,331])
(.fork (.fork (.done [902,772,308,282,1527])
(.fork (.done [1450,1608])
(.done [1450,1608,1567,361,92,509,179])))
(.done [634,179])))
private theorem test147397d18 : verify pool buyer (upper buyer) 147397 18 path147397d18=true := by decide +kernel
theorem proof147397d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 147397 (2^18) :=
  NativeUpperPathAPI.sound inv fund test147397d18
private def path81861d17 : Tree := (.fork (.done [1518,801,22,331])
(.fork (.done [1186,849,1128,68,1712,1532])
(.done [1518,1393,1182,666,1527])))
private theorem test81861d17 : verify pool buyer (upper buyer) 81861 17 path81861d17=true := by decide +kernel
theorem proof81861d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 81861 (2^17) :=
  NativeUpperPathAPI.sound inv fund test81861d17
private def path49093d16 : Tree := (.done [689,81,277,1282,1527])
private theorem test49093d16 : verify pool buyer (upper buyer) 49093 16 path49093d16=true := by decide +kernel
theorem proof49093d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 49093 (2^16) :=
  NativeUpperPathAPI.sound inv fund test49093d16
private def path32709d16 : Tree := (.fork (.done [1186,1188])
(.done [689,1005,1282,1527]))
private theorem test32709d16 : verify pool buyer (upper buyer) 32709 16 path32709d16=true := by decide +kernel
theorem proof32709d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 32709 (2^16) :=
  NativeUpperPathAPI.sound inv fund test32709d16
private def path65477d16 : Tree := (.fork (.fork (.done [1186,1188])
(.fork (.fork (.done [172,1282,1527])
(.done [172,308,98,1754,505,1532]))
(.fork (.fork (.fork (.done [607,1183,745,246])
(.done [172,1470,24,1188]))
(.fork (.done [172,1282,1527])
(.done [1186,68,505,1532])))
(.fork (.done [172,1282,1527])
(.fork (.done [172,145,88,505,1532])
(.fork (.done [172,1257])
(.fork (.done [607,1599,745,246])
(.done [634,376,1717]))))))))
(.fork (.done [779,1424,1282,1527])
(.fork (.fork (.done [827,103,1601,1646,1532])
(.done [1433,535,98,1128,1532]))
(.done [1186,1188]))))
private theorem test65477d16 : verify pool buyer (upper buyer) 65477 16 path65477d16=true := by decide +kernel
theorem proof65477d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 65477 (2^16) :=
  NativeUpperPathAPI.sound inv fund test65477d16
private def path37d7 : Tree := (.fork (.fork (.fork (.done [1473,226])
(.done [541,1602,1563,1182,1527]))
(.fork (.done [541,243,646,471,1527])
(.fork (.done [1251,1527])
(.done [1560,1602,1563,1182,1527]))))
(.fork (.fork (.fork (.done [1322,210,582,1621,385,922,1337,1128,1532])
(.done [541,946,1525,1708,1283,1337,1128,1532]))
(.done [1473,1525,1708,1283,1253,1128,1532]))
(.done [1706,243,1252,1532])))
private theorem test37d7 : verify pool buyer (upper buyer) 37 7 path37d7=true := by decide +kernel
theorem proof37d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 37 (2^7) :=
  NativeUpperPathAPI.sound inv fund test37d7
end CollatzConjecture.NativeLowerClockBookForest

namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path101d9 : Tree := (.fork (.fork (.fork (.fork (.done [541,947,442,1563,1282,1709,1524])
(.fork (.done [1312,1465,1283,162,328,1532])
(.done [1312,1465,1283,1023])))
(.done [541,1536,1338,1284,1228,1709,1524]))
(.done [541,947,1390,1602,1563,1182,1527]))
(.fork (.done [541,947,442,1563,1467,1397,1709,1524])
(.fork (.done [541,947,1466,1182,1527])
(.fork (.done [541,947,1709,1524])
(.done [1706,442,1563,1709,1524])))))
private theorem test101d9 : verify pool buyer (upper buyer) 101 9 path101d9=true := by decide +kernel
theorem proof101d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 101 (2^9) :=
  NativeUpperPathAPI.sound inv fund test101d9
private def path357d9 : Tree := (.fork (.fork (.done [1215,591,671,1536,1338,1128,1532])
(.done [1534,99]))
(.fork (.fork (.fork (.done [1706,243,294,1532])
(.done [586,818,1285,1252,1532]))
(.fork (.fork (.done [541,897])
(.done [1251,1183,6,542,1709,1524]))
(.done [1451,277,1410,751,855,728])))
(.done [1706,243,1282,1709,1524])))
private theorem test357d9 : verify pool buyer (upper buyer) 357 9 path357d9=true := by decide +kernel
theorem proof357d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 357 (2^9) :=
  NativeUpperPathAPI.sound inv fund test357d9
private def path229d8 : Tree := (.done [541,946,1709,1524])
private theorem test229d8 : verify pool buyer (upper buyer) 229 8 path229d8=true := by decide +kernel
theorem proof229d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 229 (2^8) :=
  NativeUpperPathAPI.sound inv fund test229d8
private def path21d9 : Tree := (.done [882,1625,1606,1128,68,1532])
private theorem test21d9 : verify pool buyer (upper buyer) 21 9 path21d9=true := by decide +kernel
theorem proof21d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21 (2^9) :=
  NativeUpperPathAPI.sound inv fund test21d9
private def path277d11 : Tree := (.fork (.fork (.done [882,1625,1606,98,1213])
(.fork (.fork (.fork (.done [172,1324,1473,1724])
(.done [172,933,922]))
(.fork (.done [1186,950,294,1532])
(.done [1518,1701,1525,1527])))
(.fork (.done [882,1625,1473,1724])
(.done [1518,946]))))
(.done [1490,1433,138,1123,156,1103,530,784,1730,1438,1370,209,1608,1409]))
private theorem test277d11 : verify pool buyer (upper buyer) 277 11 path277d11=true := by decide +kernel
theorem proof277d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 277 (2^11) :=
  NativeUpperPathAPI.sound inv fund test277d11
private def path1301d13 : Tree := (.fork (.done [1473,226,176])
(.fork (.fork (.fork (.fork (.fork (.fork (.done [1606,342,1107])
(.done [805,226]))
(.done [805,1252,1530,1532]))
(.fork (.done [1606,177])
(.done [1606,342,1107])))
(.done [1473,1404,341]))
(.fork (.done [1606,342,1107])
(.done [805,226])))
(.fork (.done [1473,1404,341])
(.fork (.fork (.fork (.done [1656,342,1107])
(.done [1160,116,512]))
(.done [1606,1182,646,471,1527]))
(.done [1473,1284,819,292,505,1532])))))
private theorem test1301d13 : verify pool buyer (upper buyer) 1301 13 path1301d13=true := by decide +kernel
theorem proof1301d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1301 (2^13) :=
  NativeUpperPathAPI.sound inv fund test1301d13
private def path5397d15 : Tree := (.fork (.done [1215,670,1536])
(.fork (.fork (.fork (.fork (.done [1606,177,1366,1611])
(.done [541,226,1257,1611]))
(.fork (.done [1606,1106,955])
(.done [541,946,1404,341])))
(.done [1473,140,1611]))
(.fork (.done [541,946,1404,341])
(.done [541,946,1128,990,292,1530,1532]))))
private theorem test5397d15 : verify pool buyer (upper buyer) 5397 15 path5397d15=true := by decide +kernel
theorem proof5397d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5397 (2^15) :=
  NativeUpperPathAPI.sound inv fund test5397d15
private def path21781d15 : Tree := (.fork (.fork (.fork (.done [1606,395,299])
(.done [535,1564,360]))
(.fork (.fork (.done [541,360])
(.fork (.done [578,472,286,573,727])
(.done [1606,1338,1714,1213])))
(.fork (.fork (.fork (.done [1606,395,1611])
(.done [1473,1654,1611]))
(.done [541,360]))
(.done [1606,395,299]))))
(.fork (.fork (.done [541,145,722,7,1714,1213])
(.fork (.done [1518,0,1527])
(.done [1606,1338,1213])))
(.done [1606,395,1409])))
private theorem test21781d15 : verify pool buyer (upper buyer) 21781 15 path21781d15=true := by decide +kernel
theorem proof21781d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21781 (2^15) :=
  NativeUpperPathAPI.sound inv fund test21781d15
private def path13589d14 : Tree := (.fork (.fork (.done [1606,98,444,32,1213])
(.done [1606,177,1366,1611]))
(.done [1473,226,176]))
private theorem test13589d14 : verify pool buyer (upper buyer) 13589 14 path13589d14=true := by decide +kernel
theorem proof13589d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13589 (2^14) :=
  NativeUpperPathAPI.sound inv fund test13589d14
private def path3349d12 : Tree := (.done [1706,243,98,1213])
private theorem test3349d12 : verify pool buyer (upper buyer) 3349 12 path3349d12=true := by decide +kernel
theorem proof3349d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3349 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3349d12
private def path789d10 : Tree := (.done [882,1625,1325,933,687,1370,209,1608,361,1565])
private theorem test789d10 : verify pool buyer (upper buyer) 789 10 path789d10=true := by decide +kernel
theorem proof789d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 789 (2^10) :=
  NativeUpperPathAPI.sound inv fund test789d10
private def path149d9 : Tree := (.fork (.done [1325,933,922,1128,68,1532])
(.fork (.fork (.fork (.done [352,450,1061,1316,317,1338,30,1213])
(.fork (.done [541,1701,413,1410,288])
(.fork (.done [1473,851,653])
(.done [1473,226,1257,1566,395]))))
(.fork (.done [1215,1536,1338,30,1213])
(.fork (.done [1215,246])
(.fork (.done [1473])
(.done [541,1512,84])))))
(.fork (.fork (.done [541,1226])
(.done [1473]))
(.fork (.fork (.done [1706,243])
(.done [1473]))
(.fork (.done [1606,98,423])
(.fork (.done [1560,243])
(.done [1473])))))))
private theorem test149d9 : verify pool buyer (upper buyer) 149 9 path149d9=true := by decide +kernel
theorem proof149d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 149 (2^9) :=
  NativeUpperPathAPI.sound inv fund test149d9
private def path405d9 : Tree := (.fork (.fork (.fork (.done [172,922,1128,68,1532])
(.fork (.done [172,788,1005,1324,1473,1155])
(.done [823,855,1155,1472,1325,933,922])))
(.fork (.done [995,1501,126,154,1325,933,922])
(.done [823,1154,1724])))
(.fork (.done [1518,1517,1153,242,1707,1473,1724])
(.done [1518,1390,1602,1563,1182,326,1529,1606,1128,68,1532])))
private theorem test405d9 : verify pool buyer (upper buyer) 405 9 path405d9=true := by decide +kernel
theorem proof405d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 405 (2^9) :=
  NativeUpperPathAPI.sound inv fund test405d9
private def path85d9 : Tree := (.fork (.done [1312,1465,1600])
(.done [1473]))
private theorem test85d9 : verify pool buyer (upper buyer) 85 9 path85d9=true := by decide +kernel
theorem proof85d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 85 (2^9) :=
  NativeUpperPathAPI.sound inv fund test85d9
private def path341d10 : Tree := (.fork (.done [1473])
(.done [1312,1465,1600]))
private theorem test341d10 : verify pool buyer (upper buyer) 341 10 path341d10=true := by decide +kernel
theorem proof341d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 341 (2^10) :=
  NativeUpperPathAPI.sound inv fund test341d10
private def path853d11 : Tree := (.fork (.done [1473])
(.done [1312,1465,1600]))
private theorem test853d11 : verify pool buyer (upper buyer) 853 11 path853d11=true := by decide +kernel
theorem proof853d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 853 (2^11) :=
  NativeUpperPathAPI.sound inv fund test853d11
private def path1877d11 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.done [541,1466])
(.done [1473]))
(.fork (.fork (.done [1473])
(.done [541,1466]))
(.fork (.done [634,98,506,1213])
(.fork (.fork (.done [1473])
(.done [541,1466]))
(.fork (.done [541,1599,1525,1527])
(.done [1251,1527]))))))
(.done [634,1128,423]))
(.fork (.done [541,442,1563])
(.done [1473])))
(.done [1538,78]))
(.done [541,1247,359,948,1527]))
(.done [1534,423]))
private theorem test1877d11 : verify pool buyer (upper buyer) 1877 11 path1877d11=true := by decide +kernel
theorem proof1877d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1877 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1877d11
end CollatzConjecture.NativeLowerClockBookForest
