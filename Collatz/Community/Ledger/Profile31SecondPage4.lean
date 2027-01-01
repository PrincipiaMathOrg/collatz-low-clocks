import Collatz.Community.Ledger.Profile31SecondForms
namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path361d9 : Tree := (.fork (.fork (.done [1632,369,117,1954,2318,704])
(.fork (.done [1632,986,1778,871,1987,1039])
(.fork (.done [1776,2020,1273,1616,1039])
(.done [1459,871]))))
(.fork (.fork (.done [1459,2318,704])
(.done [1459,871,1083,1617,2216,275,1042,1039]))
(.fork (.done [1632,485,2288,0,2291,664,1987,1039])
(.done [1776,2020,2056,1949,460,275,1042,1039]))))
private theorem test361d9 : verify pool buyer (upper buyer) 361 9 path361d9=true := by decide +kernel
theorem proof361d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 361 (2^9) :=
  NativeUpperPathAPI.sound inv fund test361d9
private def path233d8 : Tree := (.fork (.fork (.done [1477,462])
(.done [1632,369,117,1954,1616,1979]))
(.done [1632,485,689,1030,1980,2318,704]))
private theorem test233d8 : verify pool buyer (upper buyer) 233 8 path233d8=true := by decide +kernel
theorem proof233d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 233 (2^8) :=
  NativeUpperPathAPI.sound inv fund test233d8
private def path25d10 : Tree := (.fork (.fork (.done [783,2203,1978,1539])
(.done [783,883,2356,2179,1748,2163]))
(.fork (.fork (.fork (.done [1152,1827,2000])
(.fork (.done [627,1027,1331,2178])
(.done [627,1027,1978])))
(.fork (.done [1776,2013,1949,2178])
(.done [783,2203,1978])))
(.fork (.fork (.fork (.done [1360,1825])
(.done [1442]))
(.done [2222,412,695]))
(.done [783,2203,2178]))))
private theorem test25d10 : verify pool buyer (upper buyer) 25 10 path25d10=true := by decide +kernel
theorem proof25d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^10) :=
  NativeUpperPathAPI.sound inv fund test25d10
private def path537d10 : Tree := (.fork (.fork (.fork (.done [783,2095,1661,2163])
(.fork (.fork (.done [783,2203,1597,1998])
(.done [423,777,830,759]))
(.done [783,1243,1918,941,674])))
(.fork (.fork (.done [783,883,2321,1986,81,1042,704])
(.fork (.done [871,2213,249,1806])
(.done [1661,2163])))
(.fork (.done [783,2203,1661,2163])
(.done [2359,555,1539]))))
(.fork (.fork (.fork (.done [783,2203,1998,726])
(.done [783,2203,408,747,704]))
(.done [2359,555,669,1539]))
(.done [783,2203,1661,2163])))
private theorem test537d10 : verify pool buyer (upper buyer) 537 10 path537d10=true := by decide +kernel
theorem proof537d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 537 (2^10) :=
  NativeUpperPathAPI.sound inv fund test537d10
private def path281d9 : Tree := (.fork (.fork (.fork (.done [783,883,870,1978,739,1130,704])
(.fork (.done [783,787,226])
(.done [484,1633,309,2345,2374,270,259,80,704])))
(.fork (.fork (.done [783,2095,1978,704])
(.fork (.fork (.done [1217,1073,2374,270,1986,704])
(.fork (.done [484,369,1447,2046])
(.done [1222,2216])))
(.done [783,226,1998,840,1376,940])))
(.done [783,2095,2202,226])))
(.fork (.fork (.fork (.done [2359,1586,1272,2178,462])
(.done [2359,1586,1272,1447,1661,81,1042,704]))
(.fork (.done [2359,1701,1825,607,2374,704])
(.fork (.done [783,704])
(.fork (.done [783])
(.done [1924,460,206,1660])))))
(.done [783,230,1092,1617,2216,2325])))
private theorem test281d9 : verify pool buyer (upper buyer) 281 9 path281d9=true := by decide +kernel
theorem proof281d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 281 (2^9) :=
  NativeUpperPathAPI.sound inv fund test281d9
private def path153d8 : Tree := (.done [2288,0,2291,969,1757,689,1030,1980,2318,704])
private theorem test153d8 : verify pool buyer (upper buyer) 153 8 path153d8=true := by decide +kernel
theorem proof153d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 153 (2^8) :=
  NativeUpperPathAPI.sound inv fund test153d8
private def path89d8 : Tree := (.fork (.fork (.done [1632,485,2288,0,2291,969,1757,2374,275,1655,2318,704])
(.fork (.done [1415,1273,1616,2318,704])
(.fork (.done [1458,497,1029,2250,2082,2374,275,704])
(.fork (.done [1632,485,689,1030,1980,408,641,2271,1539])
(.done [1632,485,1760,1984,704])))))
(.fork (.done [1632,485,606,1273,1616,2318,704])
(.fork (.done [1632,485,2409,2231,986,876,2236,2374,275,1371])
(.done [1632,485,2409,2231,986,876,2236,2374,275,1655]))))
private theorem test89d8 : verify pool buyer (upper buyer) 89 8 path89d8=true := by decide +kernel
theorem proof89d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 89 (2^8) :=
  NativeUpperPathAPI.sound inv fund test89d8
private def path217d9 : Tree := (.fork (.fork (.done [2068,1892,1756,968,1995])
(.fork (.done [2068,714,2236,2374,81,258,271,275,1655])
(.fork (.fork (.done [1632,2362,1537,1707,1539])
(.done [1632,485,2359,1131,1266,474,1039]))
(.fork (.done [2068,714,1616,871])
(.done [2236,830,1403,2216])))))
(.fork (.fork (.done [1632,485,1332,944,1520,1273,1616,1978,80,1806])
(.fork (.done [1632,485,1442,817,1243,1995])
(.fork (.done [1632,485,1442,2355,2103,903])
(.fork (.done [1776,1402,258,704])
(.done [315,1361,1442,2355,2103,903,1863,428])))))
(.fork (.done [1632,485,783,817,1243,1995])
(.fork (.fork (.done [1632,485,606,420,1949,2178,674,429,1862])
(.done [1776,2020,1886,466,398,420,1949,2178,674,429,1862]))
(.fork (.done [1575,1442,870,301,2321,1986,1806])
(.done [1632,485,606,1949,1998]))))))
private theorem test217d9 : verify pool buyer (upper buyer) 217 9 path217d9=true := by decide +kernel
theorem proof217d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 217 (2^9) :=
  NativeUpperPathAPI.sound inv fund test217d9
private def path473d9 : Tree := (.done [1632,485,689,1030,1980,2318,704])
private theorem test473d9 : verify pool buyer (upper buyer) 473 9 path473d9=true := by decide +kernel
theorem proof473d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 473 (2^9) :=
  NativeUpperPathAPI.sound inv fund test473d9
private def path57d8 : Tree := (.fork (.fork (.done [1632,485,974,1231,1272,2374,977])
(.done [484,1633,2296,661,2374,1806]))
(.fork (.fork (.fork (.done [627,2216,704])
(.done [315,1361,689,1030,870,363,2211,704]))
(.fork (.fork (.done [783,787,2203,2381,675,704])
(.done [315,1361,627,2216,675,704]))
(.fork (.done [678,697,715,689,1030,870,2381])
(.fork (.done [1237,1084,2374,977])
(.done [315,1361,606,704])))))
(.fork (.done [783,1502,2201,1092,363,2211,704])
(.done [678,697,2236,1084,2374,977]))))
private theorem test57d8 : verify pool buyer (upper buyer) 57 8 path57d8=true := by decide +kernel
theorem proof57d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 57 (2^8) :=
  NativeUpperPathAPI.sound inv fund test57d8
private def path185d8 : Tree := (.fork (.fork (.done [783,2355,363,2211,704])
(.done [783,2355,1617,2216]))
(.fork (.fork (.done [2296,661,627,1616,363,2211,704])
(.fork (.done [2296,661,627,1700,1979,1806])
(.fork (.done [2296,661,627,2216])
(.done [2296,661,627,1628,1954,1041,1804,1043,704]))))
(.fork (.done [2296,661,783,2355,1617,2216])
(.fork (.fork (.done [2296,661,1442,1243,1995,832,19])
(.done [2296,661,783]))
(.done [2296,661,783,2355,363,2211,704])))))
private theorem test185d8 : verify pool buyer (upper buyer) 185 8 path185d8=true := by decide +kernel
theorem proof185d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 185 (2^8) :=
  NativeUpperPathAPI.sound inv fund test185d8
private def path121d8 : Tree := (.fork (.fork (.fork (.fork (.done [1360,1617,2178])
(.done [1360,363,2211,2319]))
(.fork (.done [783,704])
(.fork (.done [783,2178])
(.done [1442,1466,871,409]))))
(.fork (.done [1442,1466,363,2211,2319])
(.fork (.fork (.fork (.done [1360,1415,1868,920,438,1625])
(.done [1459,1756,968,1918,920,478]))
(.done [1442,152,1837,363,2211,704]))
(.done [783,870,363,2211,81,704]))))
(.fork (.done [627,2402,2049,229,1067,1415,363,2211,2319])
(.fork (.done [783,870,363,2211,704])
(.done [783,870,1868,921]))))
private theorem test121d8 : verify pool buyer (upper buyer) 121 8 path121d8=true := by decide +kernel
theorem proof121d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 121 (2^8) :=
  NativeUpperPathAPI.sound inv fund test121d8
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path249d9 : Tree := (.fork (.fork (.fork (.done [1632,485,783,871,704])
(.fork (.done [1632,485,783,871,567,1867,1998])
(.fork (.fork (.done [215,783,1617,1868])
(.done [215,783,363,2211,1806]))
(.done [1632,283,363,2211,1371]))))
(.fork (.done [715,1361,783,363,2211,640,500,409,704])
(.fork (.done [1632,485,783,871,85,2097,2319])
(.done [1632,485,783,363,2211,1707,409,704]))))
(.fork (.done [1632,485,1442,1466,871,704])
(.fork (.done [1632,485,1442,1466,871,2178])
(.fork (.fork (.done [2236,2242,2071,117,2403,398,983,1200,1446])
(.fork (.done [2222,1820,1871])
(.done [715,1467])))
(.done [1632,485,718,521,1041,822,1039])))))
private theorem test249d9 : verify pool buyer (upper buyer) 249 9 path249d9=true := by decide +kernel
theorem proof249d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 249 (2^9) :=
  NativeUpperPathAPI.sound inv fund test249d9
private def path505d9 : Tree := (.fork (.done [1632,485,783,704])
(.fork (.done [1632,485,783,363,2211,1707,409])
(.done [1118,1771,1415,1617,1700,1979,1707,409])))
private theorem test505d9 : verify pool buyer (upper buyer) 505 9 path505d9=true := by decide +kernel
theorem proof505d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 505 (2^9) :=
  NativeUpperPathAPI.sound inv fund test505d9
private def path5d6 : Tree := (.fork (.fork (.fork (.fork (.done [1590,1681,1085,1593,1966,457,811,1760,1984,1082,1916,1128,1171,1012,870,1273,1402,831])
(.done [2296,661,1924,986,1634,215,1402,831]))
(.done [2296,661,714,2236,1593,457,811,1760,1984,739,1017,1701,1402,831]))
(.fork (.fork (.done [2296,661,714,2236,1461,581,1760,1984,870,475,538,1231,1402,831])
(.done [2296,661,2409,1524,1072,1570,1152,888]))
(.done [1632,276,369,1954])))
(.fork (.fork (.fork (.done [2296,661,1459,1592,1932,125,2196,2288,0,2291,1995,507,2217,1402,831])
(.done [1451,1161,2351,210,1616,704]))
(.done [1402,831]))
(.fork (.done [1603,1484,631,1458,1402,831])
(.fork (.done [1402,831])
(.done [482,1775,1674,1963,1066,1203,1826,1250])))))
private theorem test5d6 : verify pool buyer (upper buyer) 5 6 path5d6=true := by decide +kernel
theorem proof5d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^6) :=
  NativeUpperPathAPI.sound inv fund test5d6
private def path37d6 : Tree := (.fork (.fork (.fork (.fork (.done [2222,2044,729,1273])
(.done [484,1072,1415,1199,1273]))
(.done [630,1592,1084,1384,1523,1000,2059]))
(.fork (.fork (.done [484,1085,1593,1574,1482,1159,235])
(.fork (.done [1360,1587,2147,2358,1782])
(.done [1924,1272,2368,258,704])))
(.done [1458,1430,485])))
(.fork (.fork (.fork (.done [214,484])
(.done [1458,876,2236,1783,627,1955,1587,555,704]))
(.fork (.done [214,876,715,1384])
(.fork (.done [214,1360])
(.done [1451,2349,2350,2300,1897,2288,0,2291,1756,968,1918,729,1273]))))
(.fork (.done [1458,987,368,546,1882,1120,2017,1616,1765,133,2358,627,1066,1203,802,1826,421])
(.done [1458,497,1029,1932,400,553,1907,1338,1167,2140,361,2290,1,2289,627]))))
private theorem test37d6 : verify pool buyer (upper buyer) 37 6 path37d6=true := by decide +kernel
theorem proof37d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 37 (2^6) :=
  NativeUpperPathAPI.sound inv fund test37d6
private def path21d6 : Tree := (.fork (.fork (.fork (.done [1924,2340,1384,1523,1000,1518,2337,969,1757,2086,151,964,1608,2139,451,1595,2290,1,2289,1760,1984,738,704])
(.fork (.done [1459,1964,1778,2069,576,1683,2290,1,2289,536,1030,870])
(.done [247,359,536,1030,870])))
(.done [1632,276,485,1272,1998,800,460,506,1994,1316,1466]))
(.fork (.fork (.done [1632,368,485,697,2119,576,1683,2290,1,2289,627,1955,1402,831])
(.fork (.done [1738,663,576,1683,1316,1466,1402,831])
(.done [497,1029,2237,877,987,1925,1402,831])))
(.done [497,1029,1304,1007,2290,1,2289,627,888,1402,831])))
private theorem test21d6 : verify pool buyer (upper buyer) 21 6 path21d6=true := by decide +kernel
theorem proof21d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21 (2^6) :=
  NativeUpperPathAPI.sound inv fund test21d6
private def path53d6 : Tree := (.fork (.fork (.done [497,1029,2237,877,987,1925,1272,1998,800,460,506,1994,1316,1466])
(.done [497,1029,2237,877,987,1925,1402,831]))
(.fork (.fork (.fork (.done [1459,1592,211,2348,634,813,1970,915,1460,1690,581,1492,1616,555])
(.done [1459,1592,211,1437,2414,1007,1754,328,2305,1933,1492,1272,1557]))
(.done [1459,1592,211,2348,634,813,2288,0,2291,1756,968,1918,729,1273,1616,555,1289,704]))
(.fork (.done [1459,1592,2030,1388,1335,581,1402,831])
(.fork (.fork (.done [1459,718,521,689,1127,1614,1287,1977])
(.done [1954,626,1760,118,1984,1082,870]))
(.fork (.done [1776,626,1760,118,1984,1082,539,474])
(.done [1776,1588,944,626,1272,2368,642,1371]))))))
private theorem test53d6 : verify pool buyer (upper buyer) 53 6 path53d6=true := by decide +kernel
theorem proof53d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 53 (2^6) :=
  NativeUpperPathAPI.sound inv fund test53d6
private def path13d8 : Tree := (.fork (.done [783,787,2203,977])
(.fork (.done [783,1091,1998,1722])
(.fork (.fork (.done [783,1091,1384,923,1623,44,833])
(.fork (.fork (.done [783])
(.done [783,1091,1998,800]))
(.done [783,2310,926,1977,2319,1987,274])))
(.fork (.done [1442,320,1616,460,977])
(.fork (.done [783,977])
(.fork (.done [783,1365,1039])
(.done [783,2319,1039])))))))
private theorem test13d8 : verify pool buyer (upper buyer) 13 8 path13d8=true := by decide +kernel
theorem proof13d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^8) :=
  NativeUpperPathAPI.sound inv fund test13d8
private def path141d8 : Tree := (.fork (.done [783,787,1091,2178,836])
(.fork (.fork (.fork (.done [1442,320,1987,585,1371])
(.fork (.done [889,1066,1864,941])
(.done [2359,132,931,1986])))
(.fork (.fork (.fork (.done [2359,2146,1939,1986])
(.done [606,1949,566]))
(.fork (.fork (.done [606,1949,566])
(.done [2359,2146,1939,1986]))
(.done [1592,2178,836,543,977])))
(.done [2288,0,2291,664,1621,1987,1039])))
(.fork (.fork (.fork (.done [2288,1070,2291,664,1621,977])
(.fork (.done [984,1516,1773,1066,1272])
(.done [783])))
(.fork (.done [627,1955,889,1066,1272])
(.done [783])))
(.done [783,787,2203,1509,1847,2211,1986,977]))))
private theorem test141d8 : verify pool buyer (upper buyer) 141 8 path141d8=true := by decide +kernel
theorem proof141d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 141 (2^8) :=
  NativeUpperPathAPI.sound inv fund test141d8
private def path77d7 : Tree := (.fork (.fork (.done [783,787,1091,606,1596,1616,1039])
(.fork (.fork (.done [1442,1466,1273,1616])
(.done [783,787,1617,1998,800]))
(.done [783,787,1091,606,1596,1616,1289,1039])))
(.done [783,787,2203,704]))
private theorem test77d7 : verify pool buyer (upper buyer) 77 7 path77d7=true := by decide +kernel
theorem proof77d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 77 (2^7) :=
  NativeUpperPathAPI.sound inv fund test77d7
private def path45d7 : Tree := (.done [783,787,1091,704])
private theorem test45d7 : verify pool buyer (upper buyer) 45 7 path45d7=true := by decide +kernel
theorem proof45d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 45 (2^7) :=
  NativeUpperPathAPI.sound inv fund test45d7
private def path109d8 : Tree := (.fork (.fork (.done [889,978,1663])
(.fork (.done [2288,0,2291,664,977])
(.done [1415,1142,1623,275,81,1042,1039])))
(.fork (.fork (.fork (.done [889,1616,1364,2321,1986,2318,1039])
(.done [1458,987]))
(.done [1415,1142]))
(.fork (.done [1954,1203,1567])
(.fork (.done [1152,1770,2012])
(.done [889,1143,2047,1378,1876,981])))))
private theorem test109d8 : verify pool buyer (upper buyer) 109 8 path109d8=true := by decide +kernel
theorem proof109d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 109 (2^8) :=
  NativeUpperPathAPI.sound inv fund test109d8
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path237d8 : Tree := (.fork (.fork (.done [783,787,2203])
(.fork (.done [889,1998,1408,1271])
(.fork (.done [606,2382,692,838,2219])
(.fork (.done [606,1381,313])
(.done [606,1272,1557,904])))))
(.fork (.fork (.done [783,787,2203])
(.done [606,1949,774,838,2219]))
(.fork (.done [783,787,870,2318,1039])
(.done [783,787,870,2318,385,1039]))))
private theorem test237d8 : verify pool buyer (upper buyer) 237 8 path237d8=true := by decide +kernel
theorem proof237d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 237 (2^8) :=
  NativeUpperPathAPI.sound inv fund test237d8
private def path29d6 : Tree := (.fork (.fork (.done [783,787,1091])
(.done [600,1356,1001,1522,889,1272]))
(.done [2359,2146,1617,1272,1998,800]))
private theorem test29d6 : verify pool buyer (upper buyer) 29 6 path29d6=true := by decide +kernel
theorem proof29d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29 (2^6) :=
  NativeUpperPathAPI.sound inv fund test29d6
private def path61d6 : Tree := (.fork (.fork (.done [520,719,987,1925,484,889,1272,1998,800])
(.fork (.fork (.done [520,719,987,2408,484,1616,555,704])
(.done [520,719,1415]))
(.fork (.done [2359,2146,1617,1623,704])
(.done [2359,2146,1617,1272]))))
(.fork (.fork (.done [783,787,1091,704])
(.fork (.fork (.done [889,1616,1039])
(.done [783,1091,1949,460,977]))
(.fork (.done [2222,1948,1616,81,1039])
(.fork (.done [1274,1330,1616,555,1039])
(.done [1274,1330,1616,977])))))
(.fork (.done [2359,2146,1617,1272,1512,1141,1271,2218,839,940])
(.fork (.done [2288,0,2291,664,900,1621])
(.done [783,787,1091,704])))))
private theorem test61d6 : verify pool buyer (upper buyer) 61 6 path61d6=true := by decide +kernel
theorem proof61d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 61 (2^6) :=
  NativeUpperPathAPI.sound inv fund test61d6
private def path3d6 : Tree := (.fork (.done [1575,1592,783,1090,1469,499,1915,1615,1978])
(.fork (.done [1575,1592,783,1090])
(.fork (.done [1575,468,1360,871,1978])
(.fork (.done [987,117,944,1959,1589,1385,871,1978])
(.done [2222,1919,2336,1519,117,1589,2057,2025,871,1978])))))
private theorem test3d6 : verify pool buyer (upper buyer) 3 6 path3d6=true := by decide +kernel
theorem proof3d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^6) :=
  NativeUpperPathAPI.sound inv fund test3d6
private def path35d6 : Tree := (.fork (.fork (.fork (.fork (.done [1738,663,714,877,468,1360,871,2319,384,271])
(.done [2222,905,1556,607,889,626,1756,968,2336,1519,2374,977]))
(.done [1738,663,714,877,468,1360,2206,1012,1649,2374,977]))
(.fork (.done [1361,469,987,1890,1518,2337,969,1757,2204,1261,1612,2203,871,1978,2374,977])
(.fork (.done [1575,1592,2419,1933,871,1978,2374,977])
(.done [1361,469,1157,2345,2204,1444,883,1978,2374,977]))))
(.fork (.fork (.fork (.done [924,2345,783,1466,1616,704,2374,977])
(.fork (.done [2222,604,1058])
(.done [2222,566,2178])))
(.fork (.done [2222])
(.done [2224,1567,2374,977])))
(.fork (.done [1575,1592,2237,877,987,1616,704,2374,977])
(.done [1575,1592,2237,877,987,1467,1317,1242,535,786,782,627,398,1955,606,1116,2374,977]))))
private theorem test35d6 : verify pool buyer (upper buyer) 35 6 path35d6=true := by decide +kernel
theorem proof35d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 35 (2^6) :=
  NativeUpperPathAPI.sound inv fund test35d6
private def path19d7 : Tree := (.fork (.fork (.done [1632,369,986,876,2236,627,2014,1067,1770,573,2401,1064,222,1949,460,506,996,1620,901])
(.fork (.done [1160,627,2014,1067,1770,1949,460,506,996,675])
(.done [1776,1152,907,593,945,1961,1959,1589,705,1978])))
(.fork (.fork (.done [2222,1919,2336,1519,117,1770,1949,1273])
(.done [2222,1919,969,1757,871,1083,1978]))
(.done [1632,485,974,1267,1978])))
private theorem test19d7 : verify pool buyer (upper buyer) 19 7 path19d7=true := by decide +kernel
theorem proof19d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 19 (2^7) :=
  NativeUpperPathAPI.sound inv fund test19d7
private def path83d7 : Tree := (.fork (.fork (.fork (.done [1632,485,1616,1130,1978,705,2319,81,271])
(.fork (.done [974,739,1978,705,2319,81,271])
(.done [546,946,1299,705,81,271])))
(.fork (.done [1632,485,2330,1413,2396,1272,1948,705,271])
(.fork (.fork (.done [1632,485,2330,1413,844,1272,705,271])
(.done [546,946,1962,117,1424,705,271]))
(.done [1632,485,606,8,1668,1948,705,271]))))
(.fork (.fork (.fork (.done [2222,1919,969,1757,1402,828,1289,1802,1393,271])
(.done [2222,1919,969,1757,871,2005,242,2003,1273,2397,1412,2331,1402,828,1289,1802,1393,271]))
(.fork (.done [1632,485,1890,117,1825,342,493,1669,1416,2007,705,271])
(.done [2222,1919,969,1757,871,1948,705,1986])))
(.fork (.done [1616,1130,1978,705,1986,81,271])
(.done [1616,1130,1978,1948,705,271]))))
private theorem test83d7 : verify pool buyer (upper buyer) 83 7 path83d7=true := by decide +kernel
theorem proof83d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 83 (2^7) :=
  NativeUpperPathAPI.sound inv fund test83d7
private def path51d8 : Tree := (.fork (.fork (.done [2296,661,1360,705,2319])
(.fork (.fork (.fork (.done [883,870,705,274,1288,901])
(.done [2296,661,1360,705,274,558,884,1371]))
(.done [2296,661,1360,705,2158,271]))
(.fork (.fork (.fork (.fork (.done [1632,369,1616,1039])
(.done [1632,485,712,2289,918,2381]))
(.done [1632,485,712,1949,460]))
(.fork (.fork (.done [273,1893,1949,460])
(.done [273,779,1932,2374,977]))
(.done [1632,369,1616,1039])))
(.fork (.fork (.done [1590,148,454,1949,460,1863,1813,675,2381])
(.done [2296,661,1360,1584,694,2174]))
(.fork (.done [2222,1297,1949,724])
(.fork (.done [1632,369,1760,1984,2179,460,506,996,1661,901])
(.done [350,2288,1864,1318,941])))))))
(.done [2222,1919,2336,1519,1880,626,783,787,534,1243,664,901]))
private theorem test51d8 : verify pool buyer (upper buyer) 51 8 path51d8=true := by decide +kernel
theorem proof51d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 51 (2^8) :=
  NativeUpperPathAPI.sound inv fund test51d8
private def path179d8 : Tree := (.fork (.done [2222,1919,969,1757,871,882,1978])
(.fork (.done [1632,369,2206,1917,1083,2318,789])
(.fork (.fork (.fork (.done [1632,369,705,384,271])
(.fork (.done [1632,369,2374,977])
(.fork (.done [1632,369,1091,320,2318,1371])
(.done [1632,369,1616,901]))))
(.done [1632,369,1616,1039]))
(.done [2222,1919,664,901]))))
private theorem test179d8 : verify pool buyer (upper buyer) 179 8 path179d8=true := by decide +kernel
theorem proof179d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 179 (2^8) :=
  NativeUpperPathAPI.sound inv fund test179d8
private def path115d8 : Tree := (.fork (.fork (.done [2222,2044,1820,1871,1272,1978])
(.done [1776,1152,907,593,945,1958,2049,398,1331,1200,1272,1978]))
(.done [1632,369,986,876,2236,783,1090,1287,1977,1978]))
private theorem test115d8 : verify pool buyer (upper buyer) 115 8 path115d8=true := by decide +kernel
theorem proof115d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 115 (2^8) :=
  NativeUpperPathAPI.sound inv fund test115d8
private def path243d10 : Tree := (.fork (.fork (.done [2127,2237,1157,2345,1756,968,664,901])
(.fork (.fork (.done [1632,2216,1661,384,1039])
(.done [2127,633,1949,242]))
(.done [1632,485,705,274,1288])))
(.done [1632,485,1949,2178,883,870,2288,1616,80,977]))
private theorem test243d10 : verify pool buyer (upper buyer) 243 10 path243d10=true := by decide +kernel
theorem proof243d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 243 (2^10) :=
  NativeUpperPathAPI.sound inv fund test243d10
private def path755d10 : Tree := (.fork (.fork (.fork (.fork (.done [273,1949,242])
(.fork (.done [273,783,338,827])
(.done [273,830,1621])))
(.fork (.done [273,830,1621])
(.fork (.done [273,873,1621])
(.done [273,1949]))))
(.fork (.done [1632,1616,80,977])
(.fork (.done [273,2079,705,2319,1273,1477])
(.fork (.fork (.done [1632,1616,242])
(.done [1632,2216,2380,674]))
(.done [2079,2382,2279])))))
(.fork (.fork (.fork (.done [873,1707])
(.done [705,1039]))
(.done [1949,441,943]))
(.done [873,1707,80,977])))
private theorem test755d10 : verify pool buyer (upper buyer) 755 10 path755d10=true := by decide +kernel
theorem proof755d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 755 (2^10) :=
  NativeUpperPathAPI.sound inv fund test755d10
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path499d10 : Tree := (.fork (.fork (.fork (.done [871,882,1917,1039])
(.fork (.done [871,882,1917,1288])
(.fork (.done [871,882,2172,23,1510])
(.done [871,1365,705,385,977]))))
(.fork (.fork (.done [1632,485,1616,1039])
(.done [1632,485,2027,2113,1949,1408,1271]))
(.done [1632,2318,704,1616,1082,80,977])))
(.fork (.fork (.done [1632,485,1949,460,506,996,1289,80,977])
(.done [1632,485,1949,460,506,996,1510]))
(.fork (.fork (.done [1632,485,2027,2113,1949,460,506,996,1510])
(.done [1932,1782,871,882,977]))
(.fork (.done [871,1649,1949])
(.done [783,787])))))
private theorem test499d10 : verify pool buyer (upper buyer) 499 10 path499d10=true := by decide +kernel
theorem proof499d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 499 (2^10) :=
  NativeUpperPathAPI.sound inv fund test499d10
private def path1011d10 : Tree := (.fork (.fork (.fork (.done [1632,485,1616,1082,932,789])
(.fork (.done [2079,871,882,81,271])
(.done [1632,485,145,1872])))
(.fork (.done [1632,485,1949])
(.done [1632,485,1616,1082])))
(.fork (.done [1223,194,82,1433,1949])
(.done [273,633,1303,1160,871,882])))
private theorem test1011d10 : verify pool buyer (upper buyer) 1011 10 path1011d10=true := by decide +kernel
theorem proof1011d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1011 (2^10) :=
  NativeUpperPathAPI.sound inv fund test1011d10
private def path11d7 : Tree := (.fork (.fork (.fork (.done [871,1262,1915,1615,81,2272,271])
(.fork (.fork (.fork (.done [871,384,1986])
(.fork (.done [117,1220,1587,1939,1986])
(.fork (.done [871,739,1288])
(.fork (.done [705,274,1288])
(.done [871,739])))))
(.done [871,2357,1110,2381]))
(.done [705,1539,384,1986])))
(.fork (.done [273,779,210,2303,969,1757,871,1262,1915,1615,2321,274,1288])
(.done [273,2132,1489,2077,1307,2359,738,2321,274,1288])))
(.fork (.fork (.done [871,1469,739,1508,1617,2216])
(.done [2222,604,1919,969,1757,871,1469,1978,1039]))
(.done [2222,1273,1557,801,1999,2178,2381,1661])))
private theorem test11d7 : verify pool buyer (upper buyer) 11 7 path11d7=true := by decide +kernel
theorem proof11d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^7) :=
  NativeUpperPathAPI.sound inv fund test11d7
private def path75d8 : Tree := (.fork (.fork (.fork (.done [2222,1273,2374,977])
(.done [871,1469]))
(.done [871,1615,2320,1986,1288]))
(.fork (.done [871,1469,786,782,918,242,801,1999,2374,977])
(.done [871,1469])))
private theorem test75d8 : verify pool buyer (upper buyer) 75 8 path75d8=true := by decide +kernel
theorem proof75d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 75 (2^8) :=
  NativeUpperPathAPI.sound inv fund test75d8
private def path203d8 : Tree := (.fork (.fork (.fork (.done [273,871,1469,1288])
(.fork (.done [273,871,1615,80])
(.done [117,944,974,539,474,1539,80])))
(.fork (.done [273,871,1615,1986,1288])
(.fork (.done [273,871,1615,1288])
(.done [273,918,242,801,1999,2381,692,1661]))))
(.fork (.fork (.done [273,1783,918,242,976,2375,2178])
(.done [273,1783,918,242,2381,692,1661]))
(.fork (.fork (.fork (.fork (.done [1337,1640,1316,321])
(.done [1932,918,242]))
(.done [1932,918,242,801,709,693,1814]))
(.done [1932,918,242,1948,2178]))
(.done [1932,783,1500,1243,664,901]))))
private theorem test203d8 : verify pool buyer (upper buyer) 203 8 path203d8=true := by decide +kernel
theorem proof203d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 203 (2^8) :=
  NativeUpperPathAPI.sound inv fund test203d8
private def path43d7 : Tree := (.fork (.fork (.fork (.done [2305,1782,2078,984,888,1096,494,2185,1949])
(.done [2305,1782,2078,2359,1509,2146,555,221,1939,258,1039]))
(.fork (.done [2359,1617,2216,1195,1025,649,2168,1406,692])
(.fork (.done [2066,469,876,2236,984,1998,800])
(.fork (.done [2066,469,215,2206,1365,1998,800,460,506,996])
(.done [1528,2086,783,816,1344,1109,1998,800,460,506,996])))))
(.done [1756,968,2336,1519,117,944,2216]))
private theorem test43d7 : verify pool buyer (upper buyer) 43 7 path43d7=true := by decide +kernel
theorem proof43d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 43 (2^7) :=
  NativeUpperPathAPI.sound inv fund test43d7
private def path107d8 : Tree := (.fork (.fork (.done [370,1779,613,1230,539,474,1979])
(.fork (.done [2296,661,1601,1593,809,871,221,1939,1979])
(.done [1632,485,2236,783,787,233,819,1287,1977])))
(.fork (.fork (.done [1632,369,1085,783,787,459,1090])
(.fork (.done [1495,2078,1528,1225,1078,610,93,973,233,1977])
(.done [2222,1273,2047,1378,322,1446])))
(.fork (.fork (.done [1616,221,1939,1979])
(.fork (.done [871,384,1039])
(.done [1238,2078,627,1955])))
(.done [1910,2309,320,1500,1090]))))
private theorem test107d8 : verify pool buyer (upper buyer) 107 8 path107d8=true := by decide +kernel
theorem proof107d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 107 (2^8) :=
  NativeUpperPathAPI.sound inv fund test107d8
private def path235d9 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [1783,871,1288])
(.done [1783,2216,1195,1025,2169,648,1406,692]))
(.done [1783,2359,1617,705,1986,81,1371]))
(.done [1783,783,787,980,1877,1410]))
(.fork (.done [2216,1661,996])
(.fork (.done [2216,81,1371])
(.done [705,1371]))))
(.done [2419,918,242,801,1999,1978]))
(.fork (.fork (.fork (.done [1632,485,1041,1804,384,1039])
(.done [1783,1593,809,1054,506,996]))
(.done [1632,369,1978]))
(.fork (.done [451,1783,783,787,2321,274,1288])
(.fork (.done [1632,485,1978])
(.fork (.done [1632,485,1978,1083,384,1039])
(.fork (.done [1632,485,1978,1083,274,1288])
(.done [326,2130,2194,705,1986,274,1288])))))))
private theorem test235d9 : verify pool buyer (upper buyer) 235 9 path235d9=true := by decide +kernel
theorem proof235d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 235 (2^9) :=
  NativeUpperPathAPI.sound inv fund test235d9
private def path491d9 : Tree := (.done [2222,1273,2374,977])
private theorem test491d9 : verify pool buyer (upper buyer) 491 9 path491d9=true := by decide +kernel
theorem proof491d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 491 (2^9) :=
  NativeUpperPathAPI.sound inv fund test491d9
private def path27d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [525,871,2358,918,997,507])
(.done [1590,986,871,975,2382,2279]))
(.done [1632,485,1152,945,1067,1954,81,1042,1398]))
(.fork (.done [2024,2056,705,1539,1398])
(.done [2024,2056,705,1539,1986,81,1398])))
(.fork (.fork (.done [2241,871,1649,81,1398])
(.done [1632,485,876,1361,2404,1672,117,1616,1509,1082]))
(.done [1632,485,876,1361,1557,1998,800,1748,2163,997,507])))
(.fork (.fork (.done [2024,2056,1518,2337,969,1757,705,1539,1398])
(.done [876,1361,1518,2337,969,1757,1091,1501,155,990,1288]))
(.fork (.fork (.fork (.done [2066,418,1924,986,871,882,1615,81,1398])
(.done [2070,1278,2237,877,871,1615,81,1398]))
(.done [2066,1924,986,2288,0,2291,2359,132,1764,555,1288]))
(.done [924,497,1029,2237,877,2202,1645,1011,81,1398]))))
private theorem test27d7 : verify pool buyer (upper buyer) 27 7 path27d7=true := by decide +kernel
theorem proof27d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 27 (2^7) :=
  NativeUpperPathAPI.sound inv fund test27d7
private def path91d7 : Tree := (.fork (.fork (.done [2222,1556,705,1539,1986])
(.done [2070,2243,2126,1002,2336,1519,117,1153,705,1539,1986]))
(.fork (.fork (.fork (.fork (.done [2222,1556,1616,1707,554,1705])
(.done [1430,117,871,882,1986]))
(.fork (.done [2222,1556,705,2319,1043,80])
(.fork (.done [2222,1556,2362,1766,1986])
(.done [2222,1273,1949,801,1986]))))
(.done [1632,485,1384,1616,221,1939,1986]))
(.fork (.fork (.done [1605,2126,1002,2336,1519,117,1557,1866,2179])
(.done [1605,2126,1002,2336,1519,117,871,882]))
(.done [1590,1681,713,2027,1889,2187,117,705,2319,1043,80]))))
private theorem test91d7 : verify pool buyer (upper buyer) 91 7 path91d7=true := by decide +kernel
theorem proof91d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 91 (2^7) :=
  NativeUpperPathAPI.sound inv fund test91d7
end CollatzConjecture.Profile31SecondForest
