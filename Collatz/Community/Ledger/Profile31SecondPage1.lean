import Collatz.Community.Ledger.Profile31SecondForms
namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path116d7 : Tree := (.fork (.fork (.done [1756,968,1918,1273,1616,221,1939,1082,961,783,787,883])
(.done [1415]))
(.fork (.fork (.fork (.done [2237,627])
(.done [2237,2120,2298,1316,958,1089,154,1090,1415]))
(.fork (.done [2237,627,102])
(.fork (.done [1458,1678,2339])
(.done [2237,627,1949,773,783,787]))))
(.fork (.fork (.done [2237,2051,1067,1415])
(.done [2080,1091,1792,1693,883]))
(.fork (.fork (.fork (.done [1161,1605,1316,1092])
(.done [1161,1605,1316,1583,1694,2203]))
(.done [1161,1605,2204,2203]))
(.fork (.done [2237,2051,1067,1415])
(.done [2242,777,1605,783,787]))))))
private theorem test116d7 : verify pool buyer (upper buyer) 116 7 path116d7=true := by decide +kernel
theorem proof116d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 116 (2^7) :=
  NativeUpperPathAPI.sound inv fund test116d7
private def path12d8 : Tree := (.fork (.fork (.fork (.done [876,2236,783,787])
(.done [2222]))
(.done [2222,1998]))
(.fork (.fork (.done [1605,2105,1951,1096,1952,2332,1949,1998])
(.fork (.fork (.done [117,889,1415,655,1420,1949])
(.done [273,2105,1951,1091,971]))
(.done [2222,1559,1235,1329,1272])))
(.fork (.done [910,2239,924,1634,215,1096,1952,2332,1296,1273,2216,278,63,649,411,146,2380])
(.done [910,2239,924,1634,215,1091,782,918,2218,839]))))
private theorem test12d8 : verify pool buyer (upper buyer) 12 8 path12d8=true := by decide +kernel
theorem proof12d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^8) :=
  NativeUpperPathAPI.sound inv fund test12d8
private def path140d8 : Tree := (.fork (.fork (.done [876,2236,783,787,883,1508,1617,2216])
(.fork (.done [1430,1415,1750,2368,1369,1398,270,1805,385])
(.fork (.done [876,2236,1343,966,783,787,883,180,2321,1986])
(.done [2222,1998,1350,790]))))
(.fork (.fork (.done [1605,2105,1951,1096,1949,1446,2216])
(.fork (.done [1605,2105,1951,1096,1949,1616,2321,1986])
(.fork (.fork (.done [1605,451,2250,2082,2359,1508])
(.done [2296,1431,1096,1949,1998]))
(.done [1768,2329,1616,275]))))
(.fork (.fork (.fork (.done [2222,1446,2216,506,996,1194,544,115])
(.fork (.done [2222,1446,2216,692,2169,544,115])
(.done [2222,1446,2216])))
(.fork (.done [2222,1748,2163,938,691,692,2169,544,115])
(.done [1099,1431,1096,2206,81,1805,385])))
(.fork (.done [1605,170,1757,1096,2206,2039,747])
(.done [1605,1308,1918,1273,1616,1348,2271,1043,80])))))
private theorem test140d8 : verify pool buyer (upper buyer) 140 8 path140d8=true := by decide +kernel
theorem proof140d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 140 (2^8) :=
  NativeUpperPathAPI.sound inv fund test140d8
private def path76d7 : Tree := (.fork (.done [1430,1085,2105,1951,1415,1750,2206,1083,704])
(.done [1605,1084,1431,2094,883,1976,1286,499,1469,896,667,1978,704]))
private theorem test76d7 : verify pool buyer (upper buyer) 76 7 path76d7=true := by decide +kernel
theorem proof76d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 76 (2^7) :=
  NativeUpperPathAPI.sound inv fund test76d7
private def path44d8 : Tree := (.fork (.fork (.done [1605,2105,1951,190,1221,103,720,1109,1978,704])
(.fork (.done [482,1775,1674,117,1333,1521,1153,1825,343,1062,1117,1041,1039])
(.fork (.done [1605,170,318,448,1083,704])
(.done [1605,125,450,680,794,1595,783,787,406,1110,704]))))
(.done [1605,2105,1951,1096,464,90,1949,1041,1039]))
private theorem test44d8 : verify pool buyer (upper buyer) 44 8 path44d8=true := by decide +kernel
theorem proof44d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 44 (2^8) :=
  NativeUpperPathAPI.sound inv fund test44d8
private def path172d8 : Tree := (.fork (.done [1605,2105,1951,1415,980,1877,311,2046,1041,1804,1043,258,385])
(.fork (.fork (.fork (.done [482,1775,225,1885,1521,1949,1041,1804,259,385])
(.done [1605,2105,1951,1091,787,883,1707,385]))
(.fork (.fork (.fork (.done [1605,1084,1091,1092,1949,460,2162,542])
(.fork (.fork (.done [1605,1084,606,460,976,270,1371])
(.done [1605,1084,606,1041,1371]))
(.done [1605,1084,1143,847,2178,2219,128,397])))
(.fork (.done [1605,2105,1951,1707,1804,259,1371])
(.done [1605,2105,1951,1707,1371])))
(.done [1605,2105,1951,1091,787,2207,460,114,545])))
(.fork (.done [1605,2105,1951,606,1707,385])
(.done [1458,1924,1091,787,2207,1041,1804,259,385]))))
private theorem test172d8 : verify pool buyer (upper buyer) 172 8 path172d8=true := by decide +kernel
theorem proof172d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 172 (2^8) :=
  NativeUpperPathAPI.sound inv fund test172d8
private def path108d7 : Tree := (.fork (.fork (.done [2288,0,2291,2105,1951,606,1041,1039])
(.fork (.done [2051,228,335,889,1066,1949,1748,2163,1707,2039,747])
(.done [2051,228,335,889,1415,1750,2206,1917,1707,2039,747])))
(.fork (.fork (.done [2288,0,2291,2105,1951,1066,1949,1748,2163,506,996,1055,2206,1917,1083,2319,2321,1986,704])
(.done [117,1333,1521,1153,606,2206,1917,2321,1986,704]))
(.fork (.done [627,143,889,1415,1750,1949,1748,2163,506,996,1055,1041,385])
(.done [1518,2337,1309,2143,1284,1499,1580,1905,1789,783,787,1083,704]))))
private theorem test108d7 : verify pool buyer (upper buyer) 108 7 path108d7=true := by decide +kernel
theorem proof108d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 108 (2^7) :=
  NativeUpperPathAPI.sound inv fund test108d7
private def path28d7 : Tree := (.fork (.done [2222,412,1297,1949,1748,2163,938,691])
(.fork (.fork (.done [482,1775,1153,1949,801,1999])
(.done [1584,1241]))
(.done [2222,1273,1616,1082,1916,2207,1998,800])))
private theorem test28d7 : verify pool buyer (upper buyer) 28 7 path28d7=true := by decide +kernel
theorem proof28d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28 (2^7) :=
  NativeUpperPathAPI.sound inv fund test28d7
private def path92d8 : Tree := (.fork (.fork (.done [1160,962,1973,969,1757,1584,883,1083])
(.fork (.fork (.done [1954,1949,478,1616])
(.done [1415,883,284,404,2254,1647]))
(.done [2237,877,2288,2291,960,509,1265,1616])))
(.fork (.fork (.done [1954,1949,1748,2163,2168])
(.fork (.done [1954,1949,1748,2163,384,1039])
(.done [1954,1949,921])))
(.fork (.done [2222,412,1297,2000])
(.fork (.fork (.done [2222,188,1873,2047,2216,2168])
(.fork (.done [2222,412,1297,1620,275])
(.done [1776,2020,2180,874,129,2221])))
(.done [2237,877,1880,1414,1584,384,1039])))))
private theorem test92d8 : verify pool buyer (upper buyer) 92 8 path92d8=true := by decide +kernel
theorem proof92d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 92 (2^8) :=
  NativeUpperPathAPI.sound inv fund test92d8
private def path220d8 : Tree := (.fork (.fork (.done [1632,1891,1954,1949,724])
(.done [962,1973,969,1757,451,125,2418,430,1755,783,787,883,2207,1616]))
(.fork (.fork (.done [784,1605,1316,734,1089,1083])
(.done [1632,1891,1954,1949,724]))
(.done [1632,1891,1954,1949,1748,2163,996])))
private theorem test220d8 : verify pool buyer (upper buyer) 220 8 path220d8=true := by decide +kernel
theorem proof220d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 220 (2^8) :=
  NativeUpperPathAPI.sound inv fund test220d8
private def path60d6 : Tree := (.fork (.fork (.done [1738,663,2236,1161,784,1636,1002,960,1083,2257,1110,704])
(.done [2222,1998,800,1550,2217,1616,2257,1110,704]))
(.fork (.done [1605,2290,1,2289,1518,2337,969,1757,786,782,960,1083,2257,1110,704])
(.fork (.done [482,1520,606,704])
(.done [482,1520,606,1949,1550,2217,1616,2257,1110,704]))))
private theorem test60d6 : verify pool buyer (upper buyer) 60 6 path60d6=true := by decide +kernel
theorem proof60d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 60 (2^6) :=
  NativeUpperPathAPI.sound inv fund test60d6
private def path2d6 : Tree := (.fork (.fork (.done [960,1364,2207,1415,569,606,2107,1616,704])
(.done [783,787,2357,1978,704]))
(.fork (.done [960,1364,2207,1415,569,1616,704])
(.done [783,787,1616,704])))
private theorem test2d6 : verify pool buyer (upper buyer) 2 6 path2d6=true := by decide +kernel
theorem proof2d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^6) :=
  NativeUpperPathAPI.sound inv fund test2d6
private def path34d9 : Tree := (.fork (.fork (.done [2359,1266,1231,1949,1748,81,258,1039])
(.fork (.done [664])
(.fork (.fork (.done [2359,1289,275])
(.done [2204,2203,1143,724,1289,275]))
(.done [2359,384,1039]))))
(.fork (.fork (.done [2359,738,1039])
(.fork (.fork (.done [2359,738,725,1550,2167])
(.done [2359,872]))
(.done [2359,738])))
(.done [783,787,2368,642,1371])))
private theorem test34d9 : verify pool buyer (upper buyer) 34 9 path34d9=true := by decide +kernel
theorem proof34d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 34 (2^9) :=
  NativeUpperPathAPI.sound inv fund test34d9
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path290d9 : Tree := (.fork (.fork (.done [783,787,2368,642,264,258,1039])
(.fork (.done [2359,1266,1231,882,81,258,1039])
(.fork (.done [2359,1266,1231,882,801,1999,836,1351,81,258,1039])
(.fork (.done [960,2356,606,460,1549,996,81,258,385])
(.fork (.done [2359,738,900])
(.done [2359,738,1706,557,747,81,258,385]))))))
(.fork (.fork (.fork (.fork (.done [2359,995,1707,2319,385])
(.done [2222,695,81,258,385]))
(.done [783,787,1617,1949,801,1999,81,258,385]))
(.fork (.fork (.done [783,787,1954,460,506,996,1620,901])
(.fork (.done [783,787,2368,271])
(.fork (.done [1079,1744,196,81,258,385])
(.done [1079,1617,606,460,506,996,81,258,385]))))
(.fork (.done [783,787,1041,1043,258,1371])
(.done [1920,1379,460,506]))))
(.done [2222,1662,979,1550,81,258,1039])))
private theorem test290d9 : verify pool buyer (upper buyer) 290 9 path290d9=true := by decide +kernel
theorem proof290d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 290 (2^9) :=
  NativeUpperPathAPI.sound inv fund test290d9
private def path162d8 : Tree := (.fork (.fork (.done [2222,1662,979,1617,1949,724,674,81,258,271])
(.done [2359,1707,1986,384,1039]))
(.done [960,119,1761,2368,642,264,258,271]))
private theorem test162d8 : verify pool buyer (upper buyer) 162 8 path162d8=true := by decide +kernel
theorem proof162d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 162 (2^8) :=
  NativeUpperPathAPI.sound inv fund test162d8
private def path98d7 : Tree := (.fork (.fork (.done [482,906,2110,1628,1884,568,1414,2368,642,1371])
(.fork (.fork (.fork (.fork (.done [783,787,2216,1551,1748,2163,384,1039])
(.fork (.done [783,787,898,261,2317,995,1707,384,1039])
(.done [783,787,1041,1183,271])))
(.fork (.fork (.done [960,975,1041,1039])
(.done [960,975,1041,2319,1371]))
(.fork (.fork (.done [2359,1978,175])
(.done [783,787,898,261,2270,384,1039]))
(.done [2359,2319,258,1039]))))
(.fork (.done [482,906,945,1949,1748,2163,384,1039])
(.fork (.done [783,787,2216,1551,724,384,1039])
(.fork (.done [2222,801,1999,384,1039])
(.done [1442,453,81,1039])))))
(.done [783,787,1230,1267,384,1039])))
(.fork (.done [783,787,1616,1979,2207,2368,264,258,271])
(.done [783,787,2368,264,258,1039])))
private theorem test98d7 : verify pool buyer (upper buyer) 98 7 path98d7=true := by decide +kernel
theorem proof98d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 98 (2^7) :=
  NativeUpperPathAPI.sound inv fund test98d7
private def path18d11 : Tree := (.fork (.fork (.done [2359,1130,271])
(.done [2359,1081,1978,704]))
(.fork (.fork (.fork (.done [2359,1130,271])
(.done [2222,2329,1616,704]))
(.fork (.fork (.fork (.done [2359,1130,271])
(.done [960,1366,1978,704]))
(.fork (.fork (.fork (.done [960,1366,1649,704])
(.done [2359,1130,271]))
(.fork (.fork (.done [2359,1130,271])
(.done [960,1366,1978,704]))
(.done [783,787,1369,258,1805,1039])))
(.fork (.done [960,1366,1978,704])
(.done [2359,1130,271]))))
(.fork (.done [783,787,264,80])
(.done [2359,1130,271]))))
(.done [2359,1130,271,1399,1368,1371])))
private theorem test18d11 : verify pool buyer (upper buyer) 18 11 path18d11=true := by decide +kernel
theorem proof18d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18 (2^11) :=
  NativeUpperPathAPI.sound inv fund test18d11
private def path1042d11 : Tree := (.fork (.done [783,787,2357,1978,704])
(.done [960,1984,1130,271]))
private theorem test1042d11 : verify pool buyer (upper buyer) 1042 11 path1042d11=true := by decide +kernel
theorem proof1042d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1042 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1042d11
private def path530d10 : Tree := (.done [960,1364,2207,2274,270,384,1039])
private theorem test530d10 : verify pool buyer (upper buyer) 530 10 path530d10=true := by decide +kernel
theorem proof530d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 530 (2^10) :=
  NativeUpperPathAPI.sound inv fund test530d10
private def path274d12 : Tree := (.fork (.fork (.done [2359,1266,539,474,81,1398])
(.done [2359,1130,1617,1944,531,976,81,1398]))
(.fork (.done [2359,1130,1289,275,1991,884,1371])
(.done [2359,1130,1289,275,1986,1371])))
private theorem test274d12 : verify pool buyer (upper buyer) 274 12 path274d12=true := by decide +kernel
theorem proof274d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 274 (2^12) :=
  NativeUpperPathAPI.sound inv fund test274d12
private def path2322d12 : Tree := (.fork (.fork (.fork (.done [960,1364,2207,2368,1986,384,1039])
(.done [960,1364,2207,706,1039]))
(.fork (.done [2359,1130,181,1036,2271,1986,1371])
(.done [2359,1707,1539,1986,271])))
(.fork (.fork (.fork (.fork (.fork (.fork (.fork (.done [960,2356,976,1289,275,1039])
(.done [960,883,997,81,1398]))
(.fork (.done [783,787,2374,424])
(.done [482,1153,175,2320,271])))
(.done [2359,976,1289,275,2040,643,1039]))
(.fork (.done [1228,1218,706,822,1039])
(.done [2359,2039,357,391,2269,81,258,1039])))
(.done [2359,977,1138,1991,884,1371]))
(.done [2359,1991,884,1371]))
(.done [2359,1266,539,474,1986,1371])))
private theorem test2322d12 : verify pool buyer (upper buyer) 2322 12 path2322d12=true := by decide +kernel
theorem proof2322d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2322 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2322d12
private def path1298d11 : Tree := (.fork (.fork (.done [706,1039])
(.done [1087,955,706,1986,1371]))
(.fork (.fork (.fork (.done [1087,955,706,1986,271])
(.done [1087,955,706,1039]))
(.done [2368,80,1991,884,1371]))
(.fork (.done [1087,955,706,1986,271])
(.done [1087,955,706,1039]))))
private theorem test1298d11 : verify pool buyer (upper buyer) 1298 11 path1298d11=true := by decide +kernel
theorem proof1298d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1298 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1298d11
private def path786d10 : Tree := (.done [783,787,2357,1978,704])
private theorem test786d10 : verify pool buyer (upper buyer) 786 10 path786d10=true := by decide +kernel
theorem proof786d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 786 (2^10) :=
  NativeUpperPathAPI.sound inv fund test786d10
private def path146d9 : Tree := (.done [783,787,2357,1978,704])
private theorem test146d9 : verify pool buyer (upper buyer) 146 9 path146d9=true := by decide +kernel
theorem proof146d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 146 (2^9) :=
  NativeUpperPathAPI.sound inv fund test146d9
private def path402d10 : Tree := (.fork (.fork (.done [1154,2116,1954,1616,1131,1939,1535,741,81,265,271])
(.fork (.fork (.done [2250,2082,664,932,789])
(.fork (.done [783,787,801,709,1377,976,81,258,271])
(.done [960,81,265,271])))
(.fork (.done [960,1364,2207,2274,1288,977,1138,81,265,271])
(.done [960,1364,2207,1041,1804,265,271]))))
(.fork (.fork (.done [2204,993,1617,1550,997,507,976,1289,275,1371])
(.done [1239,974,1267,1371]))
(.fork (.done [1239,974,1267,81,265,271])
(.done [772,2178,175,1139,976,81,258,271]))))
private theorem test402d10 : verify pool buyer (upper buyer) 402 10 path402d10=true := by decide +kernel
theorem proof402d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 402 (2^10) :=
  NativeUpperPathAPI.sound inv fund test402d10
private def path914d14 : Tree := (.fork (.fork (.done [960,620,1267,274])
(.done [2359,81,265,1369,1398]))
(.done [859,1199,1587,741,81,265,1369,1398]))
private theorem test914d14 : verify pool buyer (upper buyer) 914 14 path914d14=true := by decide +kernel
theorem proof914d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 914 (2^14) :=
  NativeUpperPathAPI.sound inv fund test914d14
private def path9106d15 : Tree := (.fork (.fork (.fork (.done [772,674,274,57])
(.done [960,274]))
(.fork (.fork (.done [2359,1939,259,80,645,57])
(.done [960,274,172,2099,57]))
(.done [2359,1710,271])))
(.done [315,1959,1587,741,645,57]))
private theorem test9106d15 : verify pool buyer (upper buyer) 9106 15 path9106d15=true := by decide +kernel
theorem proof9106d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9106 (2^15) :=
  NativeUpperPathAPI.sound inv fund test9106d15
private def path25490d15 : Tree := (.fork (.fork (.fork (.done [960,644,81,265,1369,1398])
(.done [482,1631,518,706,1986,1371]))
(.fork (.done [960,645])
(.done [957,517,664,645])))
(.fork (.done [482,888,1949,1587,741,1018])
(.fork (.fork (.fork (.fork (.fork (.fork (.done [865,2000,266])
(.done [364,460,645]))
(.done [315,274,172,17]))
(.done [1276,950,274,172,17,1019,645]))
(.done [960,180,271]))
(.fork (.done [482,1631,1041,101,259,80,645])
(.fork (.done [960,180,271])
(.done [1949,1748,645]))))
(.fork (.done [960,180,271])
(.done [960,180,2321,101,259,265,1369,1398])))))
private theorem test25490d15 : verify pool buyer (upper buyer) 25490 15 path25490d15=true := by decide +kernel
theorem proof25490d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25490 (2^15) :=
  NativeUpperPathAPI.sound inv fund test25490d15
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path5010d13 : Tree := (.fork (.fork (.fork (.done [2359,555,2319,2320,1986,1371])
(.done [482,1885,1623,1138,753,81,265,1369,1398]))
(.fork (.done [1239,1041,2320,1986,1371])
(.done [2359,274,172,17])))
(.done [2359,2270,180,271]))
private theorem test5010d13 : verify pool buyer (upper buyer) 5010 13 path5010d13=true := by decide +kernel
theorem proof5010d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5010 (2^13) :=
  NativeUpperPathAPI.sound inv fund test5010d13
private def path2962d12 : Tree := (.done [783,787,1948,1256,1605,664,1289,275,81,265,1369,1398])
private theorem test2962d12 : verify pool buyer (upper buyer) 2962 12 path2962d12=true := by decide +kernel
theorem proof2962d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2962 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2962d12
private def path1938d11 : Tree := (.done [2359,555,1939,1535,741,81,265,1369,1398])
private theorem test1938d11 : verify pool buyer (upper buyer) 1938 11 path1938d11=true := by decide +kernel
theorem proof1938d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1938 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1938d11
private def path82d9 : Tree := (.fork (.fork (.fork (.done [2206,1698,1110,81,258,271])
(.fork (.done [1041,1039])
(.done [1041,1804,271])))
(.fork (.done [1041,1804,271])
(.done [1041,1039])))
(.fork (.done [1041,1039])
(.fork (.fork (.done [1041,1804,259,80,384,1039])
(.done [2206,1698,1110,384,1039]))
(.fork (.fork (.done [1041,1804,259,80])
(.done [2359,132,2146]))
(.fork (.fork (.done [1041,1804,643,385])
(.done [1041,1804,2320,1986]))
(.fork (.done [2206,1698,1110])
(.done [1041,1804,259,80])))))))
private theorem test82d9 : verify pool buyer (upper buyer) 82 9 path82d9=true := by decide +kernel
theorem proof82d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 82 (2^9) :=
  NativeUpperPathAPI.sound inv fund test82d9
private def path338d9 : Tree := (.fork (.fork (.done [960,1984,1082,1916,1796,384,1039])
(.done [1323,1954,1616,1289,275,2040,1371]))
(.fork (.fork (.done [960,1984,1535,741,384,1039])
(.done [960,1984,555,384,1039]))
(.fork (.done [960,539,474,1706,1176,641,669,2319,259,2322,1039])
(.fork (.fork (.fork (.done [1041,1804,2320,789])
(.done [1041,1039]))
(.done [960,1267,1707,384,1039]))
(.fork (.done [960,883,1289,275,2040,1371])
(.done [1041,1039]))))))
private theorem test338d9 : verify pool buyer (upper buyer) 338 9 path338d9=true := by decide +kernel
theorem proof338d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 338 (2^9) :=
  NativeUpperPathAPI.sound inv fund test338d9
private def path210d8 : Tree := (.done [783,787,2357,1978,704])
private theorem test210d8 : verify pool buyer (upper buyer) 210 8 path210d8=true := by decide +kernel
theorem proof210d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 210 (2^8) :=
  NativeUpperPathAPI.sound inv fund test210d8
private def path50d7 : Tree := (.fork (.fork (.fork (.done [783,787,1066,1955,606,1616,704])
(.done [783,787,1131,738,975,987,1525,2408,1122,2061,606,1616,704]))
(.done [783,787,1948,606,1616,704]))
(.done [1337,2192,1486,2248,1632,276,1122,2061,1415,569,606,1616,704]))
private theorem test50d7 : verify pool buyer (upper buyer) 50 7 path50d7=true := by decide +kernel
theorem proof50d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 50 (2^7) :=
  NativeUpperPathAPI.sound inv fund test50d7
private def path114d9 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [974,739,81,384,1039])
(.done [212,1240,1328,2179,81,384,1039]))
(.done [974,739,1289,98,644,81,384,1039]))
(.fork (.done [1920,1379,1617,2216,6,2325,2374])
(.done [974,739])))
(.done [974,739,180,2319,271]))
(.fork (.fork (.done [974,1508,180,2319,271])
(.fork (.done [960,739,81,384,1039])
(.done [974,739,81,1039])))
(.fork (.done [974,739,249,1189,1289,275,271])
(.fork (.done [960,739,81,1039])
(.done [2222,1297,627,2216,81,1039])))))
private theorem test114d9 : verify pool buyer (upper buyer) 114 9 path114d9=true := by decide +kernel
theorem proof114d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 114 (2^9) :=
  NativeUpperPathAPI.sound inv fund test114d9
private def path370d10 : Tree := (.fork (.done [2222,1273,801,1999,2178,2374,249,1189,81,258,1805,1039])
(.fork (.fork (.fork (.done [974,1978,460,271])
(.done [974,739,384,1039]))
(.fork (.fork (.done [960,1083,271])
(.done [2206,2356,460,271]))
(.fork (.fork (.done [987,609,460,271])
(.done [2359,555,271]))
(.done [783,787,2382,271]))))
(.done [974,271])))
private theorem test370d10 : verify pool buyer (upper buyer) 370 10 path370d10=true := by decide +kernel
theorem proof370d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 370 (2^10) :=
  NativeUpperPathAPI.sound inv fund test370d10
private def path882d10 : Tree := (.fork (.done [974,1978,801,1999,2178,2374,267,1289,275,271])
(.fork (.fork (.fork (.fork (.done [2222,2324,7,278,127,271])
(.done [974,2319,271]))
(.done [974,1082,271]))
(.fork (.fork (.fork (.done [2222,1138])
(.done [2222,2324,7,271]))
(.done [974,271]))
(.done [974,2319,271])))
(.done [2222,2374,646,275])))
private theorem test882d10 : verify pool buyer (upper buyer) 882 10 path882d10=true := by decide +kernel
theorem proof882d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 882 (2^10) :=
  NativeUpperPathAPI.sound inv fund test882d10
private def path242d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [772,1661,1039])
(.done [2359,180,1039]))
(.fork (.done [960,2320,99])
(.done [960,645,99])))
(.fork (.done [482,1775,460,2320,99])
(.done [783,787,460,645,99])))
(.done [772,340,2374,1039]))
(.fork (.done [960,1796,1707,1039])
(.fork (.fork (.done [960,645])
(.done [482,1775,1866,2374]))
(.fork (.done [956,1165,664,1039])
(.done [960,1796,1039])))))
(.fork (.done [772,2179,2221,645,1039])
(.done [1084,712,1091,645,1039])))
private theorem test242d13 : verify pool buyer (upper buyer) 242 13 path242d13=true := by decide +kernel
theorem proof242d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 242 (2^13) :=
  NativeUpperPathAPI.sound inv fund test242d13
private def path4338d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [783,787,460,1039])
(.done [783,787,1091,1039]))
(.done [783,787,1269]))
(.fork (.done [1442,29,1039])
(.done [1920,1379,2169,1039])))
(.done [2222,2169,274,1288,1039]))
(.done [783,787,1748,1660,976,1039]))
(.fork (.done [783,787,1748,1660,976,303,1039])
(.fork (.done [1920,976])
(.done [1165,664,1289,275,1039]))))
private theorem test4338d13 : verify pool buyer (upper buyer) 4338 13 path4338d13=true := by decide +kernel
theorem proof4338d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4338 (2^13) :=
  NativeUpperPathAPI.sound inv fund test4338d13
private def path2290d13 : Tree := (.fork (.fork (.fork (.done [1165,664,274,1802,1986,271])
(.done [783,787,1585,526,1918,2374]))
(.fork (.done [1165,664,645,271])
(.done [1165,664,81,258,1369,1398])))
(.fork (.done [482,1775,1864,2178,2374])
(.fork (.done [1165,664,81,271])
(.fork (.fork (.done [1165,664,81])
(.done [1165,664,274,1806]))
(.fork (.fork (.done [1165,664,645,99])
(.fork (.done [1165,664,274,1543,57])
(.done [1920,2374,303,338,827])))
(.done [1165,664,274,1802,1986,271]))))))
private theorem test2290d13 : verify pool buyer (upper buyer) 2290 13 path2290d13=true := by decide +kernel
theorem proof2290d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2290 (2^13) :=
  NativeUpperPathAPI.sound inv fund test2290d13
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path6386d13 : Tree := (.fork (.done [2222,1273,1616,1866,2374])
(.fork (.done [1337,1978,1866,175])
(.fork (.fork (.done [960,1243,664])
(.done [960]))
(.fork (.fork (.done [960,975,664])
(.done [960]))
(.done [960,975,664,274,1802,1393,2367,271])))))
private theorem test6386d13 : verify pool buyer (upper buyer) 6386 13 path6386d13=true := by decide +kernel
theorem proof6386d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6386 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6386d13
private def path1266d12 : Tree := (.fork (.done [783,787,1978,1131,274,1288,1807,87])
(.fork (.done [1920,1379,1667,1131,976])
(.done [1593,193,460,506,996,976])))
private theorem test1266d12 : verify pool buyer (upper buyer) 1266 12 path1266d12=true := by decide +kernel
theorem proof1266d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1266 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1266d12
private def path3314d13 : Tree := (.fork (.done [1920,1379,1447,2381,1814,976])
(.fork (.fork (.done [783,1317,664])
(.done [1783,974]))
(.done [2222,413,1131,274,1288])))
private theorem test3314d13 : verify pool buyer (upper buyer) 3314 13 path3314d13=true := by decide +kernel
theorem proof3314d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3314 (2^13) :=
  NativeUpperPathAPI.sound inv fund test3314d13
private def path7410d14 : Tree := (.fork (.fork (.fork (.fork (.done [960,1039])
(.done [960,1796,645,502,827]))
(.done [960,1796,1706,2271,180,1039]))
(.fork (.fork (.fork (.done [1920,1379,2320,271])
(.done [1920,1379,2374,1039]))
(.done [772,2178,2320,1371]))
(.fork (.fork (.done [772,1998,2320,1039])
(.done [772,1998,2169,81,1371]))
(.done [772,2178,2320,271]))))
(.done [960,1917,1083,976]))
private theorem test7410d14 : verify pool buyer (upper buyer) 7410 14 path7410d14=true := by decide +kernel
theorem proof7410d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7410 (2^14) :=
  NativeUpperPathAPI.sound inv fund test7410d14
private def path15602d14 : Tree := (.fork (.fork (.fork (.fork (.done [482,1775,1959,898,261,2266,703,81,1371])
(.done [517,2274,1806]))
(.done [960,1796,2178,175]))
(.done [960,1917,1083,976]))
(.fork (.fork (.done [960,1796,81,271])
(.done [960,1917,1083,2040,643,271]))
(.done [517,974,81,1371])))
private theorem test15602d14 : verify pool buyer (upper buyer) 15602 14 path15602d14=true := by decide +kernel
theorem proof15602d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15602 (2^14) :=
  NativeUpperPathAPI.sound inv fund test15602d14
private def path754d11 : Tree := (.done [783,787,1091,2203,1131,1039])
private theorem test754d11 : verify pool buyer (upper buyer) 754 11 path754d11=true := by decide +kernel
theorem proof754d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 754 (2^11) :=
  NativeUpperPathAPI.sound inv fund test754d11
private def path1778d12 : Tree := (.fork (.fork (.fork (.fork (.done [960,1984,274,1288,1807,271])
(.done [2359,555,274,1288,1807]))
(.fork (.fork (.fork (.done [960,474,274,1288,1807,271])
(.done [960,474,274,1288,1807]))
(.done [960,474,274,558,1372,271]))
(.fork (.done [960,1984,274,1288,1807])
(.done [2359,739,274,1288,1807,271]))))
(.done [960,1507,1267,2320,271]))
(.fork (.fork (.done [2359,739,2320,271])
(.fork (.done [2359,739,2320])
(.done [1782,724,675,2374])))
(.done [2359,555,2320,344,1371])))
private theorem test1778d12 : verify pool buyer (upper buyer) 1778 12 path1778d12=true := by decide +kernel
theorem proof1778d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1778 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1778d12
private def path3826d14 : Tree := (.fork (.done [2359,975,2274,1051,1806,1289,275,2320,1371])
(.fork (.done [2359,975,2274,1051,1806,302])
(.fork (.done [2359,975,2274,1051,1806])
(.fork (.fork (.done [783,787,1550])
(.done [960,528]))
(.done [1306,1550,81,1371])))))
private theorem test3826d14 : verify pool buyer (upper buyer) 3826 14 path3826d14=true := by decide +kernel
theorem proof3826d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3826 (2^14) :=
  NativeUpperPathAPI.sound inv fund test3826d14
private def path12018d16 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [960])
(.done [2204,611,664]))
(.done [2359,2321,81,1371]))
(.done [772,490,567,175]))
(.fork (.done [2359,2321,81,1371])
(.fork (.fork (.done [2359,302])
(.fork (.fork (.done [2359,837,1620,166])
(.fork (.done [2359,1658,1993])
(.done [2359,2371,885,1990])))
(.fork (.fork (.done [960,81,1398])
(.done [236,292,1587,1398]))
(.fork (.fork (.done [2342,1267,81,1371])
(.done [960,1267,554,1371]))
(.done [2359,829])))))
(.done [960,2321,81,1655,1048,1372]))))
(.done [960,1267,2178,2374,977,2320,271]))
private theorem test12018d16 : verify pool buyer (upper buyer) 12018 16 path12018d16=true := by decide +kernel
theorem proof12018d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12018 (2^16) :=
  NativeUpperPathAPI.sound inv fund test12018d16
private def path44786d16 : Tree := (.done [783,787,724,976,935])
private theorem test44786d16 : verify pool buyer (upper buyer) 44786 16 path44786d16=true := by decide +kernel
theorem proof44786d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 44786 (2^16) :=
  NativeUpperPathAPI.sound inv fund test44786d16
private def path28402d15 : Tree := (.fork (.done [2359,2321,81,1371])
(.fork (.done [2359,2320,271])
(.done [969,1757,460,2166,2320,271])))
private theorem test28402d15 : verify pool buyer (upper buyer) 28402 15 path28402d15=true := by decide +kernel
theorem proof28402d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28402 (2^15) :=
  NativeUpperPathAPI.sound inv fund test28402d15
private def path7922d14 : Tree := (.fork (.fork (.fork (.fork (.done [960,1112,2319,2320,1805,1398])
(.fork (.fork (.done [863,738,55,1805,1371])
(.done [863,738,2319,301,1986]))
(.done [960,1267,1797,1034,1707,36,1986])))
(.fork (.done [960,1112])
(.done [960,1112,2319])))
(.fork (.done [960,1112])
(.done [960,1112,2319])))
(.fork (.done [468,1131,2178,2374,646,275])
(.done [974])))
private theorem test7922d14 : verify pool buyer (upper buyer) 7922 14 path7922d14=true := by decide +kernel
theorem proof7922d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7922 (2^14) :=
  NativeUpperPathAPI.sound inv fund test7922d14
private def path16114d14 : Tree := (.fork (.done [960,1112,271])
(.fork (.fork (.done [1041,1804,2321,271])
(.done [783,787,1550,271]))
(.fork (.fork (.done [482,1775,1958,1587,1939,1535,741,271])
(.done [2359,1707,139,271]))
(.fork (.done [1584,1550,271])
(.fork (.done [960,1267,182,2146,271])
(.done [772,2389,1555,1402]))))))
private theorem test16114d14 : verify pool buyer (upper buyer) 16114 14 path16114d14=true := by decide +kernel
theorem proof16114d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16114 (2^14) :=
  NativeUpperPathAPI.sound inv fund test16114d14
private def path498d13 : Tree := (.fork (.fork (.fork (.done [772,2374,1619])
(.done [783,787,974,180,1039]))
(.fork (.fork (.done [960,1267,2318,1039])
(.fork (.fork (.done [2274,87])
(.done [2274,99]))
(.fork (.fork (.done [1337,1402,829,646,87])
(.done [2062,986,2274,87]))
(.fork (.done [2359,741,645,271])
(.done [664,754,164])))))
(.done [600,1963,1402,829,645,884,1371])))
(.fork (.fork (.fork (.done [1789,664,645,271])
(.done [1442,1363,2320,300,645,99]))
(.fork (.fork (.done [960,1267,2320,300,81,271])
(.done [1084,1481,1402,829,645,271]))
(.done [2222,1273,1402,829,1657,271])))
(.done [783,787,801,2318,1039])))
private theorem test498d13 : verify pool buyer (upper buyer) 498 13 path498d13=true := by decide +kernel
theorem proof498d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 498 (2^13) :=
  NativeUpperPathAPI.sound inv fund test498d13
end CollatzConjecture.Profile31SecondForest
