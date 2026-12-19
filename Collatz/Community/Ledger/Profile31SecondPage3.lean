import Collatz.Community.Ledger.Profile31SecondForms
namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path554d10 : Tree := (.fork (.fork (.done [960,1083,738,1763,1707,81,258,385,1039])
(.fork (.done [960,1763,669,2319])
(.done [1124,367,1979,1039])))
(.fork (.done [1124,1745,1979,1039])
(.fork (.done [1124,367,1617,440,1663,81,258,385])
(.done [1124,367,2365,47,2321]))))
private theorem test554d10 : verify pool buyer (upper buyer) 554 10 path554d10=true := by decide +kernel
theorem proof554d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 554 (2^10) :=
  NativeUpperPathAPI.sound inv fund test554d10
private def path298d9 : Tree := (.fork (.fork (.done [783,787,1091,1617,460])
(.done [783,787]))
(.done [783,787,1978,1617,1230,539,474,1707]))
private theorem test298d9 : verify pool buyer (upper buyer) 298 9 path298d9=true := by decide +kernel
theorem proof298d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 298 (2^9) :=
  NativeUpperPathAPI.sound inv fund test298d9
private def path170d11 : Tree := (.fork (.fork (.fork (.done [783,787,1707])
(.fork (.done [960,555])
(.done [1604,1257,1415,81,258,385])))
(.fork (.done [450,1949,1623])
(.done [2359,931,1707])))
(.fork (.fork (.done [960,1080,1470,1113,257,1763])
(.done [272,595,1321,1415,1704,555]))
(.done [960,1091,1707])))
private theorem test170d11 : verify pool buyer (upper buyer) 170 11 path170d11=true := by decide +kernel
theorem proof170d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 170 (2^11) :=
  NativeUpperPathAPI.sound inv fund test170d11
private def path1194d11 : Tree := (.fork (.done [960,1978,1617,801,1999,81,258,1707])
(.fork (.fork (.done [960,1978,1617,724])
(.fork (.done [2359,555,1707])
(.fork (.done [864,1778,1716,828,542,2219,2174,2379,1407])
(.done [2204,1696,1408,2379,1407]))))
(.fork (.done [2359,555,1707])
(.fork (.done [960,1978,1617,460,2168,1727])
(.fork (.done [960,1978,1617,1272])
(.done [2359,685]))))))
private theorem test1194d11 : verify pool buyer (upper buyer) 1194 11 path1194d11=true := by decide +kernel
theorem proof1194d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1194 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1194d11
private def path682d10 : Tree := (.fork (.fork (.fork (.fork (.done [1768,2329,1557,976])
(.fork (.done [918,942,1039])
(.done [783,787,460,1271,2218,708,1039])))
(.done [783,787,1039]))
(.fork (.done [918,942,1273,724,675,2175,2218,708,932,789])
(.done [960,1978,1617,2362,639,220,1135,1537,1039])))
(.done [960,1978,1617,724,1271,2218,708,932,789]))
private theorem test682d10 : verify pool buyer (upper buyer) 682 10 path682d10=true := by decide +kernel
theorem proof682d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 682 (2^10) :=
  NativeUpperPathAPI.sound inv fund test682d10
private def path426d9 : Tree := (.done [960,1978,1617,1230,539,474,1707,1039])
private theorem test426d9 : verify pool buyer (upper buyer) 426 9 path426d9=true := by decide +kernel
theorem proof426d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 426 (2^9) :=
  NativeUpperPathAPI.sound inv fund test426d9
private def path106d9 : Tree := (.fork (.fork (.fork (.done [783,787,1289,1039])
(.done [783,787,1289]))
(.fork (.fork (.done [783,787,1289])
(.done [783,787,1289,1039]))
(.fork (.fork (.done [783,787,1289])
(.done [783,787,1289,1039]))
(.fork (.fork (.fork (.done [783,787,1289])
(.done [783,787,1289,1039]))
(.fork (.done [960,2319,1039])
(.done [783,2203,1094,1999,1319,932,1986,1372,42,827])))
(.fork (.done [1604,606,1289,1039])
(.done [783,787,1289]))))))
(.fork (.done [2237,877,1944,531,1289,1039])
(.done [783,787,1978,460,1289])))
private theorem test106d9 : verify pool buyer (upper buyer) 106 9 path106d9=true := by decide +kernel
theorem proof106d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 106 (2^9) :=
  NativeUpperPathAPI.sound inv fund test106d9
private def path362d10 : Tree := (.fork (.done [960,1083,1130,1707,1136,2319,1039])
(.fork (.fork (.fork (.fork (.done [610,529,932,789])
(.done [783,787,81]))
(.fork (.done [2078,1550,2167,1400,1942])
(.fork (.done [2078,2368,642,2041,1039])
(.done [1316,1706,98,1039]))))
(.done [783,787,81,1039]))
(.done [1306,1460,2368,642,2041,54,1039])))
private theorem test362d10 : verify pool buyer (upper buyer) 362 10 path362d10=true := by decide +kernel
theorem proof362d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 362 (2^10) :=
  NativeUpperPathAPI.sound inv fund test362d10
private def path874d10 : Tree := (.fork (.fork (.done [783,787,1617,2216,1289,98,57])
(.fork (.fork (.done [960,1130,1039])
(.fork (.done [960,555,1136,2319])
(.fork (.fork (.done [1226,2368,642,1655])
(.done [960,555,1289,172,99]))
(.done [1604,1716]))))
(.fork (.done [960,1083,1130,1707,1136,2319,1039])
(.fork (.fork (.done [960,1707,1807,99])
(.done [864,2206,1365,1039]))
(.done [864,1978,1617,1623,19,530])))))
(.fork (.fork (.fork (.done [892,1005,2274,1806])
(.done [960]))
(.fork (.done [664,2212,287])
(.done [2204,1795,543])))
(.done [960,1266,539,474,1136,2319,1039])))
private theorem test874d10 : verify pool buyer (upper buyer) 874 10 path874d10=true := by decide +kernel
theorem proof874d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 874 (2^10) :=
  NativeUpperPathAPI.sound inv fund test874d10
private def path234d10 : Tree := (.fork (.fork (.fork (.fork (.done [2359,703,1039])
(.done [2359,1016,156,1471,1508,703,1039]))
(.fork (.done [783,787,1949,1474,1857,901,976,1039])
(.done [1918,2329,2216])))
(.fork (.done [2359,738,1508,703,1039])
(.done [2359,703,1039])))
(.done [2359,555]))
private theorem test234d10 : verify pool buyer (upper buyer) 234 10 path234d10=true := by decide +kernel
theorem proof234d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 234 (2^10) :=
  NativeUpperPathAPI.sound inv fund test234d10
private def path746d10 : Tree := (.fork (.done [783,787,1474,1857])
(.fork (.fork (.done [2359,738,820,539,474])
(.fork (.done [2359,1939,703])
(.done [960,1761,1415,81,258,1371])))
(.fork (.done [783,787,1979,81,258,1371])
(.fork (.fork (.done [864,2368,1369,1398])
(.fork (.done [2359,555,426])
(.fork (.done [2359,555,1660,1400])
(.fork (.done [783,787,81,1042,1805,271])
(.done [770,1740,81,1042,1805,385,1039])))))
(.done [783,787,1979,81,258,2040,1371])))))
private theorem test746d10 : verify pool buyer (upper buyer) 746 10 path746d10=true := by decide +kernel
theorem proof746d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 746 (2^10) :=
  NativeUpperPathAPI.sound inv fund test746d10
private def path490d11 : Tree := (.fork (.fork (.done [783,787,1979])
(.fork (.done [783,787,1748,2163])
(.fork (.done [783,787,460])
(.done [772,2386,1620,901,976,1706,180,1539,1039]))))
(.fork (.done [783,787,81,2272,271])
(.fork (.fork (.done [783,787,1748,205])
(.fork (.done [783,787,460,506])
(.fork (.done [960,1083,1707,1039])
(.done [783,787,932,2321,1039]))))
(.done [783,787,1979]))))
private theorem test490d11 : verify pool buyer (upper buyer) 490 11 path490d11=true := by decide +kernel
theorem proof490d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 490 (2^11) :=
  NativeUpperPathAPI.sound inv fund test490d11
private def path1514d11 : Tree := (.fork (.fork (.fork (.fork (.done [30,1949,724,1289])
(.done [960,1112,1289]))
(.done [960,1112,275,2040,1039]))
(.done [960,1083,738,1231,1272,1661,976,275,2040,1039]))
(.fork (.done [783,787,81,258,1396,2040,1039])
(.fork (.done [960,1080,1016,156,1471,1508,703,1039])
(.fork (.fork (.done [960,1080,1174])
(.fork (.fork (.done [671,81,1042,1396,2040,1039])
(.fork (.done [1124,2324])
(.fork (.done [960,1916,669,1039])
(.done [960,1039]))))
(.done [2204,2355,1474,1857,1288])))
(.done [1124,976,1288,828])))))
private theorem test1514d11 : verify pool buyer (upper buyer) 1514 11 path1514d11=true := by decide +kernel
theorem proof1514d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1514 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1514d11
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path1002d10 : Tree := (.fork (.fork (.done [783,787,801,1999,708,775,1661,1289,275,2040,1039])
(.done [1124,367,2206,1365,1289,275,2040,1039]))
(.fork (.done [1124,367,2206,1365,98,1542,275,2040,1039])
(.fork (.done [1949,1550,1289,275,2040,1039])
(.done [1949,1474,1857]))))
private theorem test1002d10 : verify pool buyer (upper buyer) 1002 10 path1002d10=true := by decide +kernel
theorem proof1002d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1002 (2^10) :=
  NativeUpperPathAPI.sound inv fund test1002d10
private def path26d5 : Tree := (.fork (.fork (.fork (.fork (.done [1604,989,377,595,1321,1160,1593,924,1459,1949,1616,704])
(.done [783,787,1091,1978,704]))
(.fork (.fork (.fork (.done [600,2288,1588,1772,2403,704])
(.done [1920,1378,2183,1446,1273,704]))
(.done [783,787,1978,704]))
(.done [2222,1061,412,1297,1949,1616,704])))
(.done [960,1799,1083,1130,2357,1978,704]))
(.fork (.fork (.fork (.done [783,1243,2290,1,1588,40,5,2206,2356,704])
(.done [783,787,1091,1948,2206,2356,704]))
(.done [783,787,1091,2357,1978,704]))
(.fork (.fork (.done [783,330,1261,1612,2203,1948,1041,1039])
(.fork (.done [2136,451,1428,324,1829,1041,1039])
(.done [1442,367,1041,1039])))
(.fork (.done [1442,367,1041,1039])
(.done [783,330,1745,1041,1039])))))
private theorem test26d5 : verify pool buyer (upper buyer) 26 5 path26d5=true := by decide +kernel
theorem proof26d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 26 (2^5) :=
  NativeUpperPathAPI.sound inv fund test26d5
private def path6d8 : Tree := (.fork (.done [960,1799,1983,2258,2209,1616,1289,275,2040,1371])
(.done [1954,1203,1950,2104,2290,1,2289,117,1616,81,265,1398]))
private theorem test6d8 : verify pool buyer (upper buyer) 6 8 path6d8=true := by decide +kernel
theorem proof6d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^8) :=
  NativeUpperPathAPI.sound inv fund test6d8
private def path134d9 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [1920,1379,1550,762,1194])
(.done [2359,1939,1039]))
(.done [783,787]))
(.done [2359,639,1537,2271,1539,259,1042,271]))
(.fork (.done [1361,2410,1041,1804,271])
(.done [783,787])))
(.fork (.fork (.fork (.fork (.done [960,1984,2319])
(.done [783,787,81,258]))
(.done [783,787,2318,1039]))
(.fork (.done [984,2403,889,1041,822,271])
(.done [783,787,2319,259,1042,271])))
(.done [1954,1203,2000,1818,78,51,11,81,1042,271])))
(.fork (.done [783,787,2355,1617,2362,639,1537,2271,1539,259,1042,1805,1039])
(.fork (.done [783,787,81,1042,1805,1039])
(.done [783,787,2355,801,1999,81,265,1398]))))
private theorem test134d9 : verify pool buyer (upper buyer) 134 9 path134d9=true := by decide +kernel
theorem proof134d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 134 (2^9) :=
  NativeUpperPathAPI.sound inv fund test134d9
private def path390d9 : Tree := (.fork (.done [783,787,2355,1617,2274,1806,932,789])
(.fork (.fork (.done [1954,1203,1949,1550])
(.done [783,787,1617,2374,977,932,789]))
(.fork (.done [960,1799,1983,2260,1080])
(.fork (.done [1995,1193,506,996])
(.fork (.fork (.done [1954,1617,1052,1293,2165,259,80])
(.fork (.done [1954,1203,2000,64,726])
(.done [2359,1705])))
(.done [1954,1067,368,2374,977]))))))
private theorem test390d9 : verify pool buyer (upper buyer) 390 9 path390d9=true := by decide +kernel
theorem proof390d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 390 (2^9) :=
  NativeUpperPathAPI.sound inv fund test390d9
private def path70d9 : Tree := (.fork (.fork (.fork (.done [1954,1203,2216,932,789])
(.fork (.fork (.done [1467,738,1998,932,789])
(.fork (.done [1920,1948,1587,298,220,1939,271])
(.fork (.done [610,515,1707,271])
(.done [1467,2216,1661,530]))))
(.fork (.fork (.done [2359,220,1939,271])
(.done [2204,1795,271]))
(.fork (.done [1954,570,1044,1655,977,1807,1050])
(.done [2204,1696,1974,742,1939,271])))))
(.fork (.fork (.done [1954,1203,1041,822,1043,258,271])
(.done [1954,1203,2216,1807,1050]))
(.done [783,787,2355,739,1051,1806,81,258,271])))
(.fork (.done [1954,1203,2216,81,258,1369,1398])
(.fork (.done [783,787,2355,739,1707,271])
(.fork (.done [960,1080,37,2319,271])
(.done [783,787,2355,739,1990,271])))))
private theorem test70d9 : verify pool buyer (upper buyer) 70 9 path70d9=true := by decide +kernel
theorem proof70d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 70 (2^9) :=
  NativeUpperPathAPI.sound inv fund test70d9
private def path326d9 : Tree := (.done [1954,1203,1616,81,258,1369,1398])
private theorem test326d9 : verify pool buyer (upper buyer) 326 9 path326d9=true := by decide +kernel
theorem proof326d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 326 (2^9) :=
  NativeUpperPathAPI.sound inv fund test326d9
private def path198d9 : Tree := (.fork (.fork (.fork (.fork (.done [783,787,1468,2356,1707,2271,2319,1369,1398])
(.done [783,787,1616,1938,1537,2320,2319,1369,1398]))
(.fork (.fork (.done [1954,1203,2216,692,81,258,1369,1398])
(.done [2359,1586,2382,291,692,81,258,1369,1398]))
(.done [783,787,2355,739,185,995,1707,1369,1398])))
(.done [783,787,460,81,258,1369,1398]))
(.done [1954,1203,1616,81,258,1369,1398]))
private theorem test198d9 : verify pool buyer (upper buyer) 198 9 path198d9=true := by decide +kernel
theorem proof198d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 198 (2^9) :=
  NativeUpperPathAPI.sound inv fund test198d9
private def path454d9 : Tree := (.fork (.fork (.done [783,787,2355,1938,743,1135,1537,2271,1539,1369,1398])
(.fork (.fork (.done [1954,1203,1616,81,258,1039])
(.fork (.fork (.done [1415,1750,1716,1023,1620,1039])
(.done [1084,1962,1041,1804,1043,258,1039]))
(.fork (.done [960,1080,872,976])
(.fork (.done [783,787,674,543,1039])
(.done [783,787,674,543,976])))))
(.done [783,787,1039])))
(.fork (.done [1954,1203,1616,81,258,1369,1398])
(.fork (.done [783,787,2355,1938,221,1537,2271,1539,1369,1398])
(.fork (.fork (.done [830,828,739,1986,258,1369,1398])
(.done [1954,1203,1041,1804,258,1369,1398]))
(.fork (.done [783,787,2355,739,1369,1398])
(.fork (.done [772,2042,2216,1289])
(.done [783,787,2355,739,1289])))))))
private theorem test454d9 : verify pool buyer (upper buyer) 454 9 path454d9=true := by decide +kernel
theorem proof454d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 454 (2^9) :=
  NativeUpperPathAPI.sound inv fund test454d9
private def path38d7 : Tree := (.fork (.fork (.done [783,787,2355,2263,539,474,81,258,1039])
(.done [783,787,2355,739,1266,539,474,81,1042,271]))
(.done [2222,604,1919,2336,1519,2288,0,2291,170,599,1168,448,1584,1954,1203,1616,81,1042,1039]))
private theorem test38d7 : verify pool buyer (upper buyer) 38 7 path38d7=true := by decide +kernel
theorem proof38d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 38 (2^7) :=
  NativeUpperPathAPI.sound inv fund test38d7
private def path102d8 : Tree := (.fork (.done [783,787,1611,1466,1954,1203,1949,801,1999,1617,1041,1804,271])
(.fork (.fork (.done [2359,1849,2149,1617,1041,2367,259,1042,1039])
(.fork (.fork (.done [2204,883,739,1534,259,1398])
(.done [2204,883,81,1398]))
(.done [2204,883])))
(.fork (.fork (.done [1931,1753,2075,1954,1203,1949,724,675,81,1398])
(.fork (.fork (.done [960,1111,1647,1617,1041,385,1039])
(.done [960,1111,1647,830]))
(.done [783,787,1977,1039])))
(.fork (.fork (.done [2359,1232,975,2368,1368,259,1039])
(.done [2359,1849,2149,1512,1552,1374,81,1039]))
(.done [2222,1664,1873,1617,1041,385,259,1039])))))
private theorem test102d8 : verify pool buyer (upper buyer) 102 8 path102d8=true := by decide +kernel
theorem proof102d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 102 (2^8) :=
  NativeUpperPathAPI.sound inv fund test102d8
private def path230d8 : Tree := (.fork (.fork (.fork (.done [2222,81,1042,1039])
(.done [783,787,2355,975,1041,822,271]))
(.done [783,787,2355,975,1041,1804,1043,2272,271]))
(.fork (.fork (.done [783,787,2355,975,1041,1804,1039])
(.fork (.fork (.done [783,787,2355,1535,1537,1398])
(.done [2222,976]))
(.done [783,787,2318,1398])))
(.fork (.fork (.done [783,787,2355,975,1041,1804,271])
(.fork (.fork (.done [783,787,2355,975,1041,822,271])
(.done [783,787,2355,975,2368,1042,271]))
(.done [317,1932,1954,1203,1949,1998,2318,259,1042,271])))
(.fork (.done [2086,2137,2105,1951,1949,460,2318])
(.fork (.done [783,787,2319,2217,1041,1804,271])
(.fork (.done [772,2042,2046,81,271])
(.done [783,787,81,1042,271])))))))
private theorem test230d8 : verify pool buyer (upper buyer) 230 8 path230d8=true := by decide +kernel
theorem proof230d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 230 (2^8) :=
  NativeUpperPathAPI.sound inv fund test230d8
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path22d7 : Tree := (.fork (.fork (.done [783,787,81,258,384,1039])
(.done [1825,343,607,1949,81,258,384,1039]))
(.fork (.fork (.done [1825,343,607,1949,460,1719,545,976])
(.fork (.done [1616,884,1371])
(.done [1041,1043,258,642,1371])))
(.fork (.done [783,787,81,258,642,1371])
(.done [783,787,1082,1916,1978,1616,1288,976]))))
private theorem test22d7 : verify pool buyer (upper buyer) 22 7 path22d7=true := by decide +kernel
theorem proof22d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22 (2^7) :=
  NativeUpperPathAPI.sound inv fund test22d7
private def path86d8 : Tree := (.fork (.done [783,787,889,116,2288,0,2291,170,599,1168,448,1584,1825,343,607,1949,81,258,384,1039])
(.fork (.fork (.fork (.done [960,1761,1557,1998,800,81,1042,1039])
(.done [960,1761,889,81,1042,271]))
(.done [2359,555,1470,1364,1978,1616,274,1288]))
(.done [2359,555])))
private theorem test86d8 : verify pool buyer (upper buyer) 86 8 path86d8=true := by decide +kernel
theorem proof86d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 86 (2^8) :=
  NativeUpperPathAPI.sound inv fund test86d8
private def path214d11 : Tree := (.fork (.fork (.fork (.done [783,787,81,258,384,1039])
(.fork (.fork (.done [987,2216])
(.done [2222,1273,2328,1289]))
(.done [2359,555,642,1371])))
(.fork (.fork (.fork (.done [783,787,81,1042,1805,1039])
(.done [810,877,1623,996]))
(.done [783,787,81,258,384,1039]))
(.done [772,2004,774,2219,2174,1289,275,1654,74,1371])))
(.fork (.done [81,258,384,1039])
(.fork (.done [2359,555,1371])
(.fork (.fork (.done [1091,1647,1041,1039])
(.fork (.done [960,1982,474,1655,1288])
(.done [2359,555])))
(.done [2359,555,274,1288])))))
private theorem test214d11 : verify pool buyer (upper buyer) 214 11 path214d11=true := by decide +kernel
theorem proof214d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 214 (2^11) :=
  NativeUpperPathAPI.sound inv fund test214d11
private def path1238d11 : Tree := (.fork (.done [783,787,81,258,384,1039])
(.fork (.fork (.done [783,787,81,1042,1805,1039])
(.done [2359,555,1082,1916,583,1289,275,98,884,642,1371]))
(.fork (.done [987,1557,1289])
(.fork (.fork (.fork (.done [783,787,81,1042,1805,1039])
(.fork (.done [2222,1446,1661,426,35])
(.done [451,81,1042,271])))
(.done [374,730,2365,623,2321,1986,384,1039]))
(.done [783,787,81,258,1398])))))
private theorem test1238d11 : verify pool buyer (upper buyer) 1238 11 path1238d11=true := by decide +kernel
theorem proof1238d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1238 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1238d11
private def path726d10 : Tree := (.fork (.fork (.fork (.done [2359,555])
(.done [783,787,1616,1371]))
(.fork (.fork (.fork (.done [2359,883])
(.done [2359,274,1288]))
(.done [783,787,1616,1371]))
(.done [783,787,81,258,2318,1986,384,1039])))
(.done [783,787,81,258,384,1039]))
private theorem test726d10 : verify pool buyer (upper buyer) 726 10 path726d10=true := by decide +kernel
theorem proof726d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 726 (2^10) :=
  NativeUpperPathAPI.sound inv fund test726d10
private def path470d9 : Tree := (.fork (.done [783,787,81,258,384,1039])
(.fork (.fork (.fork (.done [783,787,81,1042,823,1039])
(.fork (.done [988,987,1041,1039])
(.done [2359,555,460])))
(.fork (.done [783,787,81,1042,1805,1039])
(.done [783,787,1041,271])))
(.done [783,787,1957,1881,117,888,1616,642,1371])))
private theorem test470d9 : verify pool buyer (upper buyer) 470 9 path470d9=true := by decide +kernel
theorem proof470d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 470 (2^9) :=
  NativeUpperPathAPI.sound inv fund test470d9
private def path54d7 : Tree := (.fork (.fork (.fork (.done [783,787,1617,1041,822,1043,258,384,1039])
(.done [783,787,1617,1041,1039]))
(.done [445,1605,2290,1,2289,1076,355,1415,1199,1948,1616,81,258,384,1039]))
(.fork (.done [632,170,599,1948,1616])
(.done [445,1605,2290,1,2289,2189,1524,2063,2237,2257,1699,2207,1616])))
private theorem test54d7 : verify pool buyer (upper buyer) 54 7 path54d7=true := by decide +kernel
theorem proof54d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 54 (2^7) :=
  NativeUpperPathAPI.sound inv fund test54d7
private def path118d7 : Tree := (.fork (.fork (.fork (.done [2222,1665,1873,1948,1616,274,1288])
(.done [988,351,2245,1451,522,911,1415,1948,1616]))
(.fork (.done [783,787,1091,81,258,1371])
(.done [2359,555,1135,1537,1617,1949,81,258,1986,384,1039])))
(.fork (.done [1467,1756,968,2336,1519,117,888,1616])
(.fork (.fork (.done [117,888,1616,81,258,1371])
(.done [2222,81,258,1371]))
(.fork (.fork (.fork (.done [2222,81,258,1371])
(.done [1467,739,384,1039]))
(.done [783,787,274,1288]))
(.fork (.done [2222,81,258,1371])
(.done [2222,1665,1873,1616,81,258,1371]))))))
private theorem test118d7 : verify pool buyer (upper buyer) 118 7 path118d7=true := by decide +kernel
theorem proof118d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 118 (2^7) :=
  NativeUpperPathAPI.sound inv fund test118d7
private def path14d5 : Tree := (.fork (.fork (.fork (.done [2222,704])
(.fork (.done [520,719,468,1360,1518,2337,969,1757,1041,1804,259,80])
(.done [1442,320,89,1756,968,2336,1519,1041,1804,259,80])))
(.fork (.fork (.done [1783,450,2085,107,1163,2089,2290,1,2289,2112,1359,1525,2188,1415,2399,1199,704])
(.done [783,787,1978,704]))
(.fork (.done [2359,1132,511,1617,1772,606,704])
(.done [2359,1132,511,1617,1041,1039]))))
(.fork (.fork (.fork (.done [1041,1804,259,80])
(.fork (.done [2359,2040,1371])
(.done [783,787,2355,738,975,2206,1698,2256,704])))
(.fork (.done [783,787,2355,738,975,2368,642,384,1039])
(.done [783,787,2355,704])))
(.fork (.fork (.done [783,787,2355,738,975,1616,1986,384,1039])
(.fork (.done [520,719,2294,485,1616,384,1039])
(.done [783,787,2355,1949,801,1999,2178,704])))
(.done [783,787,2355,704]))))
private theorem test14d5 : verify pool buyer (upper buyer) 14 5 path14d5=true := by decide +kernel
theorem proof14d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^5) :=
  NativeUpperPathAPI.sound inv fund test14d5
private def path30d6 : Tree := (.fork (.fork (.fork (.done [1518,2337,969,1757,704])
(.fork (.fork (.done [783,883,2357,2256,704])
(.done [1518,2337,969,1757,1361,1573,277,704]))
(.done [1954,1203,1201,704])))
(.fork (.fork (.done [2350,1897,1782,1518,2337,969,1757,704])
(.fork (.done [783,1243,2290,1,1962,704])
(.done [1776,2020,1772,606,1948,704])))
(.fork (.done [783,787,2253,2093,1745,738,975,1200,1330,704])
(.fork (.done [2222,1873,843,2182,1379,1948,704])
(.done [2222,1873,1875,1876,981,1201,974,1978,704])))))
(.fork (.fork (.done [783,1243,2290,1,2289,2024,1588,1958,1041,259,80])
(.done [783,787,1091,1243,2290,1,2289,485,704]))
(.done [783,787,2355,2357,928,2207,704])))
private theorem test30d6 : verify pool buyer (upper buyer) 30 6 path30d6=true := by decide +kernel
theorem proof30d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30 (2^6) :=
  NativeUpperPathAPI.sound inv fund test30d6
private def path62d6 : Tree := (.fork (.fork (.fork (.done [783,1756,968,2336,1519,1415,1870,1821,1948,2216])
(.done [783,787,2355,738,975,1041,1804,259,80]))
(.fork (.done [783,787,1091,1243,2290,1,2289,974,739])
(.done [1442,453,1756,968,2336,1519,1415,704])))
(.fork (.fork (.done [783,787,2355,1756,968,2336,1519,1415,704])
(.done [783,787,2355,704]))
(.fork (.done [2359,975,1041,1804,259,80])
(.fork (.done [960,1983,118,1984,1617,1041,1804,259,80])
(.done [783,787,1091,1243,869,969,1757,739,259,80])))))
private theorem test62d6 : verify pool buyer (upper buyer) 62 6 path62d6=true := by decide +kernel
theorem proof62d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 62 (2^6) :=
  NativeUpperPathAPI.sound inv fund test62d6
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path1d6 : Tree := (.fork (.fork (.fork (.fork (.done [1776,2020,1152,1629,1885,1273,1616,2319,704])
(.fork (.done [1632,485,2359,132,555,275,1371])
(.done [1632,485,984,1881,1415])))
(.done [1632,485,2288,0,2291,1995,507]))
(.fork (.done [1632,485,606,1824,1273,1616,2319,704])
(.fork (.done [1632,485,2288,0,2291,1995,507])
(.done [1920,2046,844]))))
(.fork (.done [1632,485,2288,0,2291,1995,507])
(.done [1632,485,1442,1125,1978,704])))
private theorem test1d6 : verify pool buyer (upper buyer) 1 6 path1d6=true := by decide +kernel
theorem proof1d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^6) :=
  NativeUpperPathAPI.sound inv fund test1d6
private def path33d6 : Tree := (.fork (.fork (.fork (.done [1632,485,1122,2061,986,876,2236,1756,968,1918,729,1662,441])
(.done [1632,485,2288,0,2291,1995,996,2380]))
(.fork (.fork (.done [1632,485,627,1331,494,568,978,441])
(.done [1632,485,984,1881,117,1616]))
(.done [1632,485,689,2256,976,704])))
(.fork (.fork (.fork (.done [1632,485,783,787,1091])
(.done [1632,485,536,1030,1980,1617]))
(.done [1632,485,536,1030,1980,704]))
(.fork (.done [1632,485,689,2256,1617])
(.fork (.done [1632,485,536,1980,1371])
(.done [1632,369,117,1151,1520])))))
private theorem test33d6 : verify pool buyer (upper buyer) 33 6 path33d6=true := by decide +kernel
theorem proof33d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 33 (2^6) :=
  NativeUpperPathAPI.sound inv fund test33d6
private def path17d7 : Tree := (.fork (.fork (.fork (.done [117,1825,607,689,1978,275,81,704])
(.done [1442,453,1317,664,901,275,81,1371]))
(.fork (.fork (.done [1442,453,1501,2036,1273,2216,506,996,461,1820,441])
(.fork (.done [783,2203])
(.done [1442,453])))
(.done [484,1633,117,1825,607,1760,118,1131,738,1617,2216,506,996,461,1512,1271])))
(.fork (.done [484,277,283,117,1825,607,689,2356,2318,704])
(.fork (.fork (.done [2359,132,555,872])
(.done [2359,132,1509,381,1173,1617,2216]))
(.done [2222,460,997,507]))))
private theorem test17d7 : verify pool buyer (upper buyer) 17 7 path17d7=true := by decide +kernel
theorem proof17d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^7) :=
  NativeUpperPathAPI.sound inv fund test17d7
private def path81d7 : Tree := (.fork (.fork (.fork (.done [2222,1820,441,460])
(.done [984,1773,1825,607,689,2356,460]))
(.done [484,1415,2399,1750,2216]))
(.fork (.fork (.fork (.fork (.done [627,1955,871,1469,2179,460])
(.fork (.done [450,1760,1984,738,460])
(.done [627,1203,1147,1949,460])))
(.done [2359,132,1617,2216]))
(.done [484,1825,607,1756,968,1918,729,460]))
(.fork (.done [627,849,1383,2335,1150,415,191,871,1914,499,1615,2356,1987,704])
(.fork (.done [1438,2196,125,2008,346,1949,460])
(.done [484,1825,607,1756,968,1918,729,460])))))
private theorem test81d7 : verify pool buyer (upper buyer) 81 7 path81d7=true := by decide +kernel
theorem proof81d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 81 (2^7) :=
  NativeUpperPathAPI.sound inv fund test81d7
private def path49d6 : Tree := (.fork (.fork (.fork (.done [2288,0,2291,664,977])
(.fork (.done [783,787,2203,1273,1700,1082,704])
(.fork (.done [484,416,1828,1273,2216,2179])
(.fork (.done [484,369,1925,871,2356,1661,704])
(.fork (.done [2288,1274,1330,1564,1597])
(.done [984,711,1564,1597,1949]))))))
(.done [2222,2178]))
(.done [2288,0,2291,1995,507]))
private theorem test49d6 : verify pool buyer (upper buyer) 49 6 path49d6=true := by decide +kernel
theorem proof49d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 49 (2^6) :=
  NativeUpperPathAPI.sound inv fund test49d6
private def path9d8 : Tree := (.fork (.fork (.done [484,1616,2320,704])
(.done [627,710,1415,1750,1949]))
(.fork (.done [1384,1152,1415,1750,1949,1273,1616,81,258,822,1039])
(.done [1360,1616,1986,81,258,822,1039])))
private theorem test9d8 : verify pool buyer (upper buyer) 9 8 path9d8=true := by decide +kernel
theorem proof9d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^8) :=
  NativeUpperPathAPI.sound inv fund test9d8
private def path137d9 : Tree := (.fork (.fork (.done [1776,2020,2406,1616])
(.fork (.fork (.fork (.fork (.fork (.done [1442,213,1617,1827])
(.done [1920,1379,2046]))
(.fork (.done [484,1998,479,921])
(.done [484,570,2286])))
(.done [1360,1617,1331,1751]))
(.done [718,521,606,1330,460,1660]))
(.fork (.fork (.done [1776,2020,1884,1415,460,1660])
(.done [1442,88,871,1469,2320,704]))
(.done [1442,88,1384,1963,1550,1660]))))
(.fork (.done [2288,0,2291,1995,1660])
(.fork (.done [484,1616])
(.fork (.fork (.done [1442,33,1978,1806])
(.done [627,710,1998,921]))
(.done [718,521,871,1469,738,274,1987,1806])))))
private theorem test137d9 : verify pool buyer (upper buyer) 137 9 path137d9=true := by decide +kernel
theorem proof137d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 137 (2^9) :=
  NativeUpperPathAPI.sound inv fund test137d9
private def path393d9 : Tree := (.fork (.done [1776,2020,1153,1616,81,258,822,1039])
(.fork (.done [1459,718,521,871,1469,1978,704])
(.done [1384,117,1954,1616,1987,704])))
private theorem test393d9 : verify pool buyer (upper buyer) 393 9 path393d9=true := by decide +kernel
theorem proof393d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 393 (2^9) :=
  NativeUpperPathAPI.sound inv fund test393d9
private def path73d7 : Tree := (.fork (.done [2288,0,2291,1995,996,2217,1616,1987,1039])
(.fork (.done [2359,1979,1344,870,1998])
(.done [2288,0,2291,1995,996,2217,1616])))
private theorem test73d7 : verify pool buyer (upper buyer) 73 7 path73d7=true := by decide +kernel
theorem proof73d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 73 (2^7) :=
  NativeUpperPathAPI.sound inv fund test73d7
private def path41d8 : Tree := (.fork (.fork (.fork (.done [1459,783,883,870,2318,704])
(.done [1632,485,1616,510,1133,738,2318,704]))
(.done [1632,485,1616,274]))
(.fork (.fork (.fork (.done [1632,485,783,1501,1793,1693,1272,1998])
(.done [1632,485,606,1668,1750,1949,1748,2163]))
(.done [715,1361,1104,1315,88,270,823,259,1371]))
(.fork (.done [1459,606,1668,1750,1949,1748,2163])
(.done [1459,974,1763,2096,84,1039]))))
private theorem test41d8 : verify pool buyer (upper buyer) 41 8 path41d8=true := by decide +kernel
theorem proof41d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 41 (2^8) :=
  NativeUpperPathAPI.sound inv fund test41d8
private def path169d9 : Tree := (.fork (.done [1632,485,1616,977])
(.fork (.done [1632,485,974,1763,270,823,259,1371])
(.fork (.done [1632,485,984,1881,1700,1845,1471,221,1939,872])
(.fork (.fork (.fork (.done [984,1881,1272,1998])
(.done [606,1082,1371]))
(.done [984,1881,1272,1998,941,1377]))
(.fork (.done [1632,485,1451,1272,2178])
(.done [576,1683,664,1621,977]))))))
private theorem test169d9 : verify pool buyer (upper buyer) 169 9 path169d9=true := by decide +kernel
theorem proof169d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 169 (2^9) :=
  NativeUpperPathAPI.sound inv fund test169d9
private def path425d9 : Tree := (.fork (.fork (.fork (.fork (.done [1459,1442,2257,1110,1661,1620,901])
(.done [1459,1442,2257,1110,2318,2321,1039]))
(.done [2236,1593,1616,2318,84,1039]))
(.fork (.done [1776,2020,1415,1750,1949,2318,2321,1039])
(.fork (.done [1459,2216,2168])
(.done [1459,1442,1987,1039]))))
(.fork (.done [1459,1041,1039])
(.fork (.done [1459,1442,88,1616,2324])
(.done [1459,689,2356,704]))))
private theorem test425d9 : verify pool buyer (upper buyer) 425 9 path425d9=true := by decide +kernel
theorem proof425d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 425 (2^9) :=
  NativeUpperPathAPI.sound inv fund test425d9
private def path105d9 : Tree := (.fork (.fork (.fork (.done [1632,485,1360,1616,258,1039])
(.fork (.fork (.done [1632,485,689,870,1041,1804,1043,258,1371])
(.done [2224,1515,1826,1331,1083]))
(.fork (.fork (.done [2374,1039])
(.done [1616]))
(.done [2382,692,1377]))))
(.fork (.done [871,1842,1083,1371])
(.done [1632,485,689,1469,275,1371])))
(.done [1632,485,984,710,2318,704]))
private theorem test105d9 : verify pool buyer (upper buyer) 105 9 path105d9=true := by decide +kernel
theorem proof105d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 105 (2^9) :=
  NativeUpperPathAPI.sound inv fund test105d9
end CollatzConjecture.Profile31SecondForest
