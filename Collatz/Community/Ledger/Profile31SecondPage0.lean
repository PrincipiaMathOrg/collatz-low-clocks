import Collatz.Community.Ledger.Profile31SecondForms
namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d9 : Tree := (.fork (.fork (.done [2222,774,830])
(.fork (.done [627,1959,1589,2274,1051,1806,1289,275])
(.done [627,1066,705])))
(.fork (.fork (.done [627,1959,1589,2368,1398])
(.fork (.fork (.done [974,739,385,1039])
(.fork (.done [627,1415,1985])
(.done [2222,460])))
(.fork (.fork (.done [627,1230,1267,385,1039])
(.fork (.done [2222,460,206,507,18])
(.fork (.done [627,2000,175,1289,275])
(.done [2222,460,175,1039]))))
(.done [627,1616,475,1267,2321,1986,1039]))))
(.done [1880,889,1415,705])))
private theorem test0d9 : verify pool buyer (upper buyer) 0 9 path0d9=true := by decide +kernel
theorem proof0d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^9) :=
  NativeUpperPathAPI.sound inv fund test0d9
private def path256d10 : Tree := (.done [2222,1273,1949,705])
private theorem test256d10 : verify pool buyer (upper buyer) 256 10 path256d10=true := by decide +kernel
theorem proof256d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 256 (2^10) :=
  NativeUpperPathAPI.sound inv fund test256d10
private def path768d11 : Tree := (.fork (.fork (.fork (.done [2359,1130])
(.fork (.fork (.done [627,1616,1400,1942,755])
(.done [627,2000]))
(.done [627,2000,1318,10,50])))
(.fork (.fork (.done [627,1949,774,746,179,271])
(.done [627,1949,801,1999,1408,1553,1141,506]))
(.done [627,1616,111,390,1034,356,271])))
(.fork (.done [627,1949,1748,2163])
(.done [627,1616,1986,1039])))
private theorem test768d11 : verify pool buyer (upper buyer) 768 11 path768d11=true := by decide +kernel
theorem proof768d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 768 (2^11) :=
  NativeUpperPathAPI.sound inv fund test768d11
private def path1792d13 : Tree := (.fork (.fork (.done [627,1949,1748,2163])
(.fork (.fork (.fork (.done [627,724])
(.done [1091]))
(.fork (.done [627,1616,175,271])
(.done [1091,271])))
(.done [627,2216])))
(.done [627,1616,1289,275]))
private theorem test1792d13 : verify pool buyer (upper buyer) 1792 13 path1792d13=true := by decide +kernel
theorem proof1792d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1792 (2^13) :=
  NativeUpperPathAPI.sound inv fund test1792d13
private def path5888d13 : Tree := (.fork (.fork (.done [627,1985,385,271])
(.fork (.done [627,1616,1289,275])
(.fork (.fork (.fork (.done [627,1748,2163])
(.done [1091,830]))
(.fork (.done [1440,171,664,829])
(.fork (.done [627,1748,2163])
(.done [1091,830]))))
(.fork (.fork (.done [627,2216])
(.done [1632,601,2365,1941,2319,1180]))
(.done [627,1748,2163])))))
(.fork (.fork (.done [627,1891,1706,1536,743,1852,669,2270,1037,1986,271])
(.fork (.done [627,1891,1706,1536,743,1986,271])
(.done [627,1891,1706,669,2270,1037,1986,271])))
(.done [627,1616,1289,275])))
private theorem test5888d13 : verify pool buyer (upper buyer) 5888 13 path5888d13=true := by decide +kernel
theorem proof5888d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5888 (2^13) :=
  NativeUpperPathAPI.sound inv fund test5888d13
private def path3840d12 : Tree := (.fork (.done [627,1616,1289,275])
(.fork (.fork (.done [627,460,996])
(.fork (.done [627,801])
(.done [627,1081,961,664,271])))
(.fork (.fork (.fork (.done [627,460,996])
(.fork (.fork (.done [627,801])
(.fork (.done [2222,746,179])
(.done [2222,2044])))
(.done [627,1725])))
(.fork (.done [117,1589,1996])
(.done [627,1706,641,271])))
(.done [1091,607,2368,385,1039]))))
private theorem test3840d12 : verify pool buyer (upper buyer) 3840 12 path3840d12=true := by decide +kernel
theorem proof3840d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3840 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3840d12
private def path128d10 : Tree := (.fork (.fork (.fork (.done [783,787,1092,1039])
(.fork (.done [1995,542])
(.done [1995,507])))
(.fork (.done [783,787,1092])
(.fork (.done [2222,460,288,997,507])
(.done [960,1112,275]))))
(.fork (.done [627,1415,704,460,206,996])
(.fork (.done [627,1949,932,2321,1804,275])
(.fork (.done [627,2408,704,801])
(.fork (.done [1316])
(.done [627,1825,1062,460,206,507]))))))
private theorem test128d10 : verify pool buyer (upper buyer) 128 10 path128d10=true := by decide +kernel
theorem proof128d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 128 (2^10) :=
  NativeUpperPathAPI.sound inv fund test128d10
private def path640d11 : Tree := (.fork (.fork (.fork (.fork (.done [1316,1949,724])
(.done [1604,1451,1616]))
(.done [2352,1616,1289,275]))
(.done [1316,1266,474,385,1039]))
(.fork (.fork (.fork (.fork (.done [783,816,506,996,1862,2168])
(.done [783,787,1092]))
(.done [1316,1584,1616,385,1039]))
(.fork (.done [627,689,2356,932,789])
(.fork (.done [627,1584,1616,385,1039])
(.fork (.fork (.done [2222,460,288])
(.done [960,1917,1083,2169]))
(.fork (.done [2222,1748,542,692,2169])
(.done [2222,1716,1023,692,2169]))))))
(.fork (.done [2222,1273,1616,385,1039])
(.done [1316,1978,932,789]))))
private theorem test640d11 : verify pool buyer (upper buyer) 640 11 path640d11=true := by decide +kernel
theorem proof640d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 640 (2^11) :=
  NativeUpperPathAPI.sound inv fund test640d11
private def path1664d11 : Tree := (.fork (.done [960,619,739,385,1039])
(.fork (.fork (.done [664,531,976,1289,275])
(.done [627,1066,2000,175,1289,275]))
(.fork (.done [2222,460])
(.done [1604,1451,1616,2377,1289,275]))))
private theorem test1664d11 : verify pool buyer (upper buyer) 1664 11 path1664d11=true := by decide +kernel
theorem proof1664d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1664 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1664d11
private def path384d9 : Tree := (.done [627,1616,475,538,1984,705])
private theorem test384d9 : verify pool buyer (upper buyer) 384 9 path384d9=true := by decide +kernel
theorem proof384d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 384 (2^9) :=
  NativeUpperPathAPI.sound inv fund test384d9
private def path64d9 : Tree := (.fork (.fork (.fork (.done [2365,47,2321,704])
(.fork (.done [2206,929,1110])
(.done [2222,1273,1616,501,641,704])))
(.fork (.fork (.fork (.done [1880,1751])
(.done [689,2356,1999,1625]))
(.done [2222,479,1625]))
(.done [2206,929,1110,1289,275])))
(.done [1256,1577,891,783,787,1092]))
private theorem test64d9 : verify pool buyer (upper buyer) 64 9 path64d9=true := by decide +kernel
theorem proof64d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 64 (2^9) :=
  NativeUpperPathAPI.sound inv fund test64d9
private def path320d9 : Tree := (.fork (.fork (.fork (.fork (.done [2365,623,1986,80])
(.fork (.done [627,1616,271])
(.fork (.done [2222,1273,1616,2320,1986,80])
(.done [2144,2356,2005]))))
(.fork (.done [2206,929,1110,882,2320,1986,80])
(.fork (.done [1163,783,787,1092])
(.done [2365,623,2321,704]))))
(.fork (.done [627,817,1243,664,1621])
(.done [627,817,787,1092])))
(.fork (.done [1486,2248,1161,2365,47,933])
(.done [2222,1273,2257,1110])))
private theorem test320d9 : verify pool buyer (upper buyer) 320 9 path320d9=true := by decide +kernel
theorem proof320d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 320 (2^9) :=
  NativeUpperPathAPI.sound inv fund test320d9
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path192d8 : Tree := (.fork (.done [2222,1273,2000,2178,705,1039])
(.fork (.fork (.done [2222,705,1039])
(.done [1783,2078,637,1995]))
(.fork (.done [2222,460,206,1994,783,787,1092,1039])
(.fork (.done [627,889,1091,1092,705])
(.done [2222,705])))))
private theorem test192d8 : verify pool buyer (upper buyer) 192 8 path192d8=true := by decide +kernel
theorem proof192d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 192 (2^8) :=
  NativeUpperPathAPI.sound inv fund test192d8
private def path32d6 : Tree := (.fork (.done [2222,1273,1616,1938,1537,1707,81,1042,1039])
(.fork (.fork (.done [1458,1678,1075,676,2293,1385,2206,929,1110,1984,81,1042,1039])
(.done [627,944,1959,1589,1570,1828,135,948,108,2206,929,1110,1984,81,1042,1039]))
(.fork (.done [2206,929,1110,1984,705,1039])
(.done [2123,891,2290,1070,2289,2206,929,1110,1984,81,1042,1039]))))
private theorem test32d6 : verify pool buyer (upper buyer) 32 6 path32d6=true := by decide +kernel
theorem proof32d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 32 (2^6) :=
  NativeUpperPathAPI.sound inv fund test32d6
private def path16d9 : Tree := (.fork (.fork (.done [2222,905,1556,1272,1081])
(.done [352,1457,607,398,1949,460,2215,1718,997,507,835]))
(.fork (.fork (.fork (.done [1931,2351,627,606,2368,80])
(.fork (.fork (.done [1458,468,1081])
(.fork (.fork (.done [2222,1557,774,838,177])
(.done [2222,1557,460,506,996,835]))
(.fork (.done [1632,1597,1616,1039])
(.fork (.done [1632,1949,460])
(.done [1632,1081,727,1817])))))
(.done [1632,485,2409,1985,2040,1371])))
(.fork (.done [482,1775,1153,1081])
(.done [2222,2044,1556,1616,1940,47,2321,1986,1039])))
(.fork (.done [2237,2288,0,2291,783,787,1092])
(.done [1456,171,2105,1951,606,1273,1616,2319,1039]))))
private theorem test16d9 : verify pool buyer (upper buyer) 16 9 path16d9=true := by decide +kernel
theorem proof16d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16 (2^9) :=
  NativeUpperPathAPI.sound inv fund test16d9
private def path272d10 : Tree := (.fork (.fork (.done [273,1316,352,1457,704,1620,1289,275])
(.done [273,1316,704,437]))
(.fork (.done [273,783,787,1092,2321,1986,1039])
(.fork (.done [273,918,2179,437])
(.fork (.fork (.done [1920,2395,1272,2365,47,645,339])
(.done [273,918,429,1862]))
(.done [273,918,2179,437,2163])))))
private theorem test272d10 : verify pool buyer (upper buyer) 272 10 path272d10=true := by decide +kernel
theorem proof272d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 272 (2^10) :=
  NativeUpperPathAPI.sound inv fund test272d10
private def path784d10 : Tree := (.fork (.fork (.done [273,170,1457,704,1998,800,1748,2163])
(.fork (.done [273,2237,704,2178,489,2213,1039])
(.fork (.fork (.done [2236,664,1621,2178,836])
(.done [2236,704,1998,2374,275]))
(.done [2236,664,1857]))))
(.fork (.fork (.done [1361,704,1998])
(.done [273,1316]))
(.fork (.done [1632,1081,2318,300,1039])
(.fork (.done [273,1316,704,1998])
(.done [273,1238,1361,1081])))))
private theorem test784d10 : verify pool buyer (upper buyer) 784 10 path784d10=true := by decide +kernel
theorem proof784d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 784 (2^10) :=
  NativeUpperPathAPI.sound inv fund test784d10
private def path144d9 : Tree := (.fork (.fork (.done [273,2105,1951,606,1616,1039])
(.fork (.fork (.fork (.fork (.done [1458,1081,275])
(.fork (.done [1458,1616,746,2038,643,271])
(.done [2222,2044,460,997,507])))
(.done [2222,1620,275]))
(.fork (.done [2222,905,1748,542,1661])
(.fork (.fork (.done [2222,1620,275])
(.fork (.done [2222,2044,766,1998])
(.done [1458,1081])))
(.done [1632,485,1081,1852,641,2321,1986]))))
(.done [273,783,787,1092,1616,1767,1537,1707,976,275])))
(.done [1924,2288,0,2291,783,787,1092,704,1620]))
private theorem test144d9 : verify pool buyer (upper buyer) 144 9 path144d9=true := by decide +kernel
theorem proof144d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 144 (2^9) :=
  NativeUpperPathAPI.sound inv fund test144d9
private def path400d9 : Tree := (.fork (.done [910,1592,783,787,1092,1039])
(.fork (.fork (.fork (.fork (.done [482,1775,1415,1272,1082,2319,1986])
(.fork (.done [2236,627,1949,460])
(.done [2236,627,974,1763])))
(.fork (.done [273,2359,1267,1508])
(.done [1632,485,1949,460])))
(.fork (.done [482,1775,1884,1066,606,1949,460])
(.done [2222,479,1556,1616])))
(.done [1458,876,776,373,811,170,1457,1273,1616,1986])))
private theorem test400d9 : verify pool buyer (upper buyer) 400 9 path400d9=true := by decide +kernel
theorem proof400d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 400 (2^9) :=
  NativeUpperPathAPI.sound inv fund test400d9
private def path80d7 : Tree := (.fork (.fork (.fork (.done [1458,876,1592,1084,1082,1916,1266,539,474,275,81,1042,271])
(.done [2079,1316,2036,974,539,474,1617,705,274]))
(.done [2222,932,789]))
(.fork (.done [1458,876,1924,2288,0,2291,2105,1951,606,1949,801,1999,705,81,1042,271])
(.fork (.done [2222,932,789])
(.fork (.done [1985,1131,1016,1471,221,1537,1707,81,1042,271])
(.done [1458,876,1361,606,1616])))))
private theorem test80d7 : verify pool buyer (upper buyer) 80 7 path80d7=true := by decide +kernel
theorem proof80d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 80 (2^7) :=
  NativeUpperPathAPI.sound inv fund test80d7
private def path48d6 : Tree := (.fork (.fork (.fork (.fork (.done [1924,2288,0,2291,2105,1951,606,1596,705,1039])
(.done [282,986,2243,627,1206,624,889,1415,980,1877,1874,1446,705,1039]))
(.fork (.done [1302,632,783,787,1092,2357,1978,705,1039])
(.fork (.done [1924,1068,467,1954,1205,974,1267,738,1080,705,1039])
(.done [1950,2104,664,1621,2357,1978,705,1039]))))
(.fork (.done [482,1775,1153,2057,974,1984,705,1039])
(.fork (.fork (.done [1603,1929,2235,2069,705,271])
(.fork (.done [1222,705,1039])
(.done [1632,1737,484,1925,627,705,1039])))
(.done [2224,421,1878,571,1597,607,974,1984,705,1039]))))
(.fork (.done [2222,2044,1919,969,1757,1317,2105,1951,606,1596,1949,801,1999,705,1039])
(.fork (.done [1590,1737,1122,2061,2288,2291,2359,132,1266,539,474,1039])
(.fork (.done [2222,2044,604,1919,969,1757,1827,1596,1949,801,1999,705,1039])
(.done [2222,2044,1748,542,1039])))))
private theorem test48d6 : verify pool buyer (upper buyer) 48 6 path48d6=true := by decide +kernel
theorem proof48d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 48 (2^6) :=
  NativeUpperPathAPI.sound inv fund test48d6
private def path8d7 : Tree := (.fork (.done [1632,1925,1518,2337,969,1757,1616])
(.fork (.fork (.done [1632,574,1598,1155,715,2413,807,2068,1361,1616])
(.done [1458,215,1616]))
(.fork (.done [1632,1925,2237,1616])
(.done [2222,1273]))))
private theorem test8d7 : verify pool buyer (upper buyer) 8 7 path8d7=true := by decide +kernel
theorem proof8d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8 (2^7) :=
  NativeUpperPathAPI.sound inv fund test8d7
private def path72d8 : Tree := (.fork (.fork (.done [1632,1925,627,889,1415,1949,705,1289,275,81,1042,271])
(.fork (.fork (.done [2236,1084,1954,1203,2179])
(.done [1605,664,1621,705]))
(.fork (.fork (.done [1603,1082,2357,275,81,1042,271])
(.done [1776,2023,1948,2382,291,692]))
(.fork (.done [1605,664,1621,2179])
(.done [1678,1427,1415,705])))))
(.done [2224,421,570,1949,705,275,81,1042,271]))
private theorem test72d8 : verify pool buyer (upper buyer) 72 8 path72d8=true := by decide +kernel
theorem proof72d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 72 (2^8) :=
  NativeUpperPathAPI.sound inv fund test72d8
private def path200d8 : Tree := (.fork (.done [1632,1925,627,889,1616,705,1289,275,81,1042,271])
(.fork (.done [1632,986,1430,712,1954,1616,705])
(.fork (.fork (.done [1616,90,1949,774,841])
(.done [1955,1415,1949,460,288,506,1289,81,271]))
(.fork (.fork (.fork (.fork (.done [1605,2359,460,507])
(.done [1458,214,1415,1949,460,288]))
(.done [1605,2359,1289,1039]))
(.done [1605,2359,1039]))
(.fork (.fork (.done [1605,2359,1039])
(.fork (.done [1605,2359,542])
(.done [1632,1925,2274,1051,1806])))
(.done [1458,214,606,1949,774,841]))))))
private theorem test200d8 : verify pool buyer (upper buyer) 200 8 path200d8=true := by decide +kernel
theorem proof200d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 200 (2^8) :=
  NativeUpperPathAPI.sound inv fund test200d8
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path40d10 : Tree := (.fork (.done [627,889,1954,1616])
(.fork (.fork (.fork (.done [1969,1954,1272,460,2215,1718,289])
(.done [627,889,705,81,258,1039]))
(.done [627,889,705,1051,1806,1401]))
(.done [1954,2206,1998,543])))
private theorem test40d10 : verify pool buyer (upper buyer) 40 10 path40d10=true := by decide +kernel
theorem proof40d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 40 (2^10) :=
  NativeUpperPathAPI.sound inv fund test40d10
private def path552d10 : Tree := (.fork (.fork (.fork (.fork (.done [1954,1616])
(.done [1361,1616,977]))
(.done [1954,1616,1987,789]))
(.fork (.done [1954,1616])
(.done [1954,1616,977])))
(.fork (.done [627,889,1954,1616])
(.fork (.fork (.fork (.fork (.fork (.done [627,889,1616,181,2319,2320,789])
(.done [627,889,1616,1987,789]))
(.fork (.done [1776,889,1616,2162])
(.done [627,2207,705,977])))
(.fork (.done [627,889,1954,1616,2162])
(.done [627,889,705,275,977])))
(.done [2072,891,2359,1939,81,258,1039]))
(.fork (.done [627,2013,1272,724,1351,506,996,2162])
(.fork (.done [627,889,705,1991,977])
(.done [627,889,1954,1616,506]))))))
private theorem test552d10 : verify pool buyer (upper buyer) 552 10 path552d10=true := by decide +kernel
theorem proof552d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 552 (2^10) :=
  NativeUpperPathAPI.sound inv fund test552d10
private def path296d9 : Tree := (.fork (.fork (.done [1632,369,1588,1958,1616,506,2162])
(.fork (.done [2128,635,1415,460,2215,1718,506])
(.fork (.fork (.done [1632,369,2206,1289,275,81,1042,271])
(.fork (.done [1632,369,2206])
(.done [1223,1054,288])))
(.fork (.done [117,1333,460,2215,1718])
(.done [1632,369,2206])))))
(.done [606,1616]))
private theorem test296d9 : verify pool buyer (upper buyer) 296 9 path296d9=true := by decide +kernel
theorem proof296d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 296 (2^9) :=
  NativeUpperPathAPI.sound inv fund test296d9
private def path168d8 : Tree := (.fork (.fork (.fork (.fork (.done [1954,1054])
(.done [117,102,1333,1272,774,2374,977]))
(.done [1518,2337,969,1757,705,1804,1039]))
(.fork (.fork (.done [606,2274,1051,1806,1289,275,81,1042,271])
(.done [606,705,1804,1039]))
(.done [1932,1239,1995,159,996])))
(.done [627,1733,1209,889,606,1616]))
private theorem test168d8 : verify pool buyer (upper buyer) 168 8 path168d8=true := by decide +kernel
theorem proof168d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 168 (2^8) :=
  NativeUpperPathAPI.sound inv fund test168d8
private def path104d8 : Tree := (.done [627,889,1954,1616])
private theorem test104d8 : verify pool buyer (upper buyer) 104 8 path104d8=true := by decide +kernel
theorem proof104d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 104 (2^8) :=
  NativeUpperPathAPI.sound inv fund test104d8
private def path232d10 : Tree := (.fork (.fork (.done [2222,1273,705,1051,1806,1289,275,81,1042,1039])
(.fork (.fork (.done [1675,851,1628,1557,1869])
(.done [2222,1273,705,81,1042,1371]))
(.done [2222,1273,705,1289,275,81,1042,1039])))
(.fork (.fork (.fork (.done [1776,2057,1979,1976,1286,81,1039])
(.fork (.fork (.done [1776,2057,1617,1557])
(.done [2222,1446,1512,1141,693,938,691]))
(.done [1776,2057,91,2000])))
(.done [2222,1273,705,1051,1806,1289,275,81,1039]))
(.fork (.fork (.done [2222,1273,705,1039])
(.done [2359,1039]))
(.done [783,787,81,1042,1039]))))
private theorem test232d10 : verify pool buyer (upper buyer) 232 10 path232d10=true := by decide +kernel
theorem proof232d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 232 (2^10) :=
  NativeUpperPathAPI.sound inv fund test232d10
private def path744d10 : Tree := (.fork (.fork (.done [1028,496,606,1616,801,1999])
(.done [878,451,783,787,686,1912]))
(.fork (.done [2224,1202,889,1616,705,81,1042,1039])
(.fork (.done [1632,1253,1333,1616,801,1999,566,1867])
(.fork (.done [2222,905,1866,567])
(.done [1632,2288,2229,705])))))
private theorem test744d10 : verify pool buyer (upper buyer) 744 10 path744d10=true := by decide +kernel
theorem proof744d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 744 (2^10) :=
  NativeUpperPathAPI.sound inv fund test744d10
private def path488d9 : Tree := (.done [1568,1354,1067,888,590,1826,91,1949,705,1042,1039])
private theorem test488d9 : verify pool buyer (upper buyer) 488 9 path488d9=true := by decide +kernel
theorem proof488d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 488 (2^9) :=
  NativeUpperPathAPI.sound inv fund test488d9
private def path24d6 : Tree := (.fork (.fork (.done [1458,876,606,1616,81,1039])
(.fork (.done [1458,876,606,1949,705,80])
(.fork (.done [2222,2044,1556,1616,976,1289,275])
(.done [1458,876,606,1949,1616,976,275]))))
(.fork (.fork (.fork (.done [2222,905,2390,976,1289])
(.fork (.done [627,1332,103,705,271])
(.done [1257,606,1616,976,1289])))
(.done [1518,2337,969,1757,606,1949,1616,81,1042,271]))
(.fork (.done [2222,905,1556,1616,1039])
(.fork (.done [1924,1415,846,1142,1949,1616,1039])
(.done [627,889,1415,846,1142,1616,1039])))))
private theorem test24d6 : verify pool buyer (upper buyer) 24 6 path24d6=true := by decide +kernel
theorem proof24d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 24 (2^6) :=
  NativeUpperPathAPI.sound inv fund test24d6
private def path56d9 : Tree := (.fork (.fork (.fork (.done [627,974,1131])
(.done [627,1616,271]))
(.fork (.fork (.done [627,974,1131])
(.done [984,570,1620,81,1039]))
(.fork (.done [627,1616,271])
(.fork (.done [627,175,977])
(.done [627,974,1090])))))
(.done [2222,175,1289,81,1039]))
private theorem test56d9 : verify pool buyer (upper buyer) 56 9 path56d9=true := by decide +kernel
theorem proof56d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 56 (2^9) :=
  NativeUpperPathAPI.sound inv fund test56d9
private def path312d10 : Tree := (.fork (.fork (.fork (.done [2222,1447,460,997,507])
(.done [1458,876,1518,2337,783,787]))
(.fork (.done [2222,1447,801])
(.done [2222,1447,1620,531])))
(.fork (.fork (.fork (.fork (.done [1632,1481,1616,1985,384,259,1039])
(.fork (.done [1415,2000])
(.done [1632,1481,1616,1985])))
(.done [2222,175,563,384,1804,1039]))
(.fork (.done [1954,774,841,2174,693,290,169])
(.done [2222,1294,2281])))
(.fork (.fork (.done [1458,2243,783,787,1039])
(.fork (.done [2222,175,1039])
(.done [1458,1361,627,1616,259,80])))
(.fork (.done [1415,1557,506,996,835])
(.done [1415,460,2162,542])))))
private theorem test312d10 : verify pool buyer (upper buyer) 312 10 path312d10=true := by decide +kernel
theorem proof312d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 312 (2^10) :=
  NativeUpperPathAPI.sound inv fund test312d10
private def path824d10 : Tree := (.fork (.done [1458,876,606,2274,1051,1806,1289,81,1039])
(.fork (.fork (.done [2222,1447,1186,1371])
(.done [1458,1361,627,1616,385,80]))
(.done [1458,1361,606,974,1267,1039])))
private theorem test824d10 : verify pool buyer (upper buyer) 824 10 path824d10=true := by decide +kernel
theorem proof824d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 824 (2^10) :=
  NativeUpperPathAPI.sound inv fund test824d10
private def path184d8 : Tree := (.fork (.fork (.done [1458,876,606,1616,1039])
(.fork (.done [1518,2337,960,1798,1080,81,1042,1039])
(.fork (.fork (.done [627,460,2162])
(.fork (.done [627,460,507,2381,1813])
(.done [627,1273,1199,2365,47,2321,1986,1039])))
(.done [2236,2079,1604,705,271]))))
(.fork (.fork (.done [1632,1891,606,1616,1039])
(.fork (.fork (.fork (.done [1924,1361,460,1719,2214,2163])
(.fork (.fork (.done [2222,976,1039])
(.fork (.done [2222,2221])
(.done [2236,1687,705,259,1371])))
(.done [1924,1361,606,460,2163])))
(.done [1924,1616]))
(.done [117,944,1616,275])))
(.done [1458,2342,337,793,1361,606,1230,1267,81,1042,1039])))
private theorem test184d8 : verify pool buyer (upper buyer) 184 8 path184d8=true := by decide +kernel
theorem proof184d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 184 (2^8) :=
  NativeUpperPathAPI.sound inv fund test184d8
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path120d8 : Tree := (.fork (.fork (.fork (.done [2236,855,2075,868,960,1080])
(.done [1518,2337,969,1757,606,1949,460]))
(.fork (.fork (.done [2222,2044,1556,1616])
(.done [2236,606,1949,460]))
(.fork (.done [2236,606,1949,1550])
(.done [2236,606,1949,460,976,1289,81,1039]))))
(.fork (.done [1518,2337,1210,73,102,1616])
(.done [1924,2288,2291,1604,606,1949,460])))
private theorem test120d8 : verify pool buyer (upper buyer) 120 8 path120d8=true := by decide +kernel
theorem proof120d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 120 (2^8) :=
  NativeUpperPathAPI.sound inv fund test120d8
private def path248d8 : Tree := (.fork (.fork (.fork (.done [2222,479,1556,974,1131])
(.done [1458,876,974,1131]))
(.done [1458,876,1924,974,1131]))
(.fork (.fork (.done [236,1567,1949,801,726])
(.fork (.done [1616])
(.done [2222,479,1556,705,385,1654,1039])))
(.fork (.fork (.fork (.done [1632,1122,2061,1557])
(.done [910,1574,705,1039]))
(.fork (.fork (.done [2224,1567,1149,399,705,1039])
(.fork (.done [1632,1001,1677,1828,1091,1289,1654,1039])
(.done [1632,1001,1677,1828,1616,1178,300,1039])))
(.done [1458,876,606,1955,888,705,1371])))
(.done [1458,468,712,1616,384,259,1042,1039]))))
private theorem test248d8 : verify pool buyer (upper buyer) 248 8 path248d8=true := by decide +kernel
theorem proof248d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 248 (2^8) :=
  NativeUpperPathAPI.sound inv fund test248d8
private def path4d7 : Tree := (.fork (.done [1084,1415,2106,607,1949,1748,2163])
(.fork (.fork (.fork (.done [1084,1415,1949])
(.fork (.done [1084,1954,1203,1097,1949])
(.done [1084,1925,354,2028,1949])))
(.done [2237,877,987,1384,416,1949,1748,2163]))
(.fork (.done [1084,117,40,5,1949,1748,2163])
(.done [1084,1588,1958,659,40,5,1949,1748,2163]))))
private theorem test4d7 : verify pool buyer (upper buyer) 4 7 path4d7=true := by decide +kernel
theorem proof4d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^7) :=
  NativeUpperPathAPI.sound inv fund test4d7
private def path68d7 : Tree := (.fork (.fork (.fork (.fork (.done [2222,604,1058])
(.done [522,911,1091,1839,2036]))
(.done [1084,627,1949,801,1999]))
(.fork (.fork (.done [1084,627,1949,1550,2217,2206,1917,1080,1979,666,897,799])
(.done [1084,1518,2337,1918]))
(.done [1084,627,1949,1748,2163,2380])))
(.fork (.fork (.fork (.done [1084,627,1949,1269,704])
(.fork (.done [1084,2288,1962])
(.done [2250,2082,783,787,1083,1617])))
(.done [2250,2082,783,787,1444,672,973]))
(.done [1084,627,1949,801,1999])))
private theorem test68d7 : verify pool buyer (upper buyer) 68 7 path68d7=true := by decide +kernel
theorem proof68d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 68 (2^7) :=
  NativeUpperPathAPI.sound inv fund test68d7
private def path36d7 : Tree := (.fork (.fork (.done [1756,968,2336,1519,2338,1679,1459,1949,1748,2163])
(.fork (.done [2222,704])
(.fork (.done [1242,1090,1949,1748,2163])
(.done [1462,1784,1782,1949,1748,2163]))))
(.fork (.fork (.fork (.done [1756,968,2336,1519,1085,1161,1415,2206,1110])
(.done [2222,1447,144,1949,2178]))
(.fork (.fork (.fork (.done [1242,1090,1949,2178])
(.done [960,1080]))
(.done [2359,132,1083,384,1039]))
(.done [1242,1090,1949,724,2381,169])))
(.fork (.done [1776,1152,1884,2110,1959,1589,1949,2178])
(.fork (.done [1442,367,1415,2107,830,270,1039])
(.fork (.fork (.done [2222,2044,1948,1415,2107])
(.done [603,783,816]))
(.done [1259,2079,1496,2080,783,816,1083,384,1039]))))))
private theorem test36d7 : verify pool buyer (upper buyer) 36 7 path36d7=true := by decide +kernel
theorem proof36d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 36 (2^7) :=
  NativeUpperPathAPI.sound inv fund test36d7
private def path100d7 : Tree := (.fork (.fork (.fork (.done [1756,968,2336,1519,627,1418,1145,1949,1748,2163])
(.done [1756,968,2336,1519,627,1206,889,1415,2206,1110,1707,1986,274]))
(.done [1756,968,2336,1519,2060,1123,369,1415,1616,1082,1916,472,799,1039]))
(.fork (.fork (.fork (.fork (.done [783,816,1745,724])
(.done [783,816,1745,1111,1917,1083,263,743,221,1939,137]))
(.fork (.done [783,816,1745,2178,2220,2218,839])
(.fork (.fork (.done [783,816,1745,1616,2040,643,1371])
(.fork (.done [1084,883,175,646,1051,1806])
(.done [1084,2288,1748,2163,976,646,1051,1806])))
(.done [783,816,1745,724]))))
(.fork (.fork (.done [783,787,1745,1616,1082,474,1939,137,1039])
(.done [783,787,1745,1616,2319,259,271]))
(.done [2222,604,1058,1272,724])))
(.done [783,816,1745,704])))
private theorem test100d7 : verify pool buyer (upper buyer) 100 7 path100d7=true := by decide +kernel
theorem proof100d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 100 (2^7) :=
  NativeUpperPathAPI.sound inv fund test100d7
private def path20d7 : Tree := (.fork (.done [2237,1459,1415,1198,2398,1616,2257,1110])
(.fork (.fork (.fork (.done [1084,1111,2256,1987,789])
(.done [1415,1616,2257,1110,1041,822,1043,258,1039]))
(.done [600,1588,116,1415,1272]))
(.fork (.fork (.done [2222,604,1058,1272])
(.fork (.done [2237,468,1360,1924,2108,1751,250,653,1379])
(.fork (.done [2079,1352,2107])
(.done [2237,468,369,882,384,1039]))))
(.fork (.done [1161,1320,594,632,664,1621])
(.done [2237,1678,2293,1041,822,1043,258,1039])))))
private theorem test20d7 : verify pool buyer (upper buyer) 20 7 path20d7=true := by decide +kernel
theorem proof20d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^7) :=
  NativeUpperPathAPI.sound inv fund test20d7
private def path84d8 : Tree := (.fork (.done [2190,1415,1198,2398,2216,1405,801])
(.fork (.done [1756,968,1918,1273,1616,2257,1110])
(.done [1756,968,1918,1273,607,1949,1998])))
private theorem test84d8 : verify pool buyer (upper buyer) 84 8 path84d8=true := by decide +kernel
theorem proof84d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 84 (2^8) :=
  NativeUpperPathAPI.sound inv fund test84d8
private def path212d9 : Tree := (.done [1756,968,1918,1273,1616,2257,1110])
private theorem test212d9 : verify pool buyer (upper buyer) 212 9 path212d9=true := by decide +kernel
theorem proof212d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 212 (2^9) :=
  NativeUpperPathAPI.sound inv fund test212d9
private def path468d9 : Tree := (.fork (.fork (.done [2222,413,1273,1557])
(.fork (.fork (.fork (.done [1933,689,2356,1984,2271,704])
(.fork (.done [2190,984,980,1877,1822,58,323,1627,1411,1379])
(.done [2222,1556,1616,1985])))
(.done [2190,984,1111,2256,1985,81,1039]))
(.fork (.fork (.done [1041,1804,259,1039])
(.done [2222,1297,1564,1289,704]))
(.fork (.done [516,471,1584,1289,704])
(.done [2190,888,398,1289,704])))))
(.fork (.fork (.done [2222,1297,1949,724,1289,704])
(.fork (.done [2222,1297,1949,1289,704])
(.done [2237,1415,1949,1512,1140,161])))
(.fork (.done [2222,1297,1949,1512,1140,161])
(.fork (.fork (.done [2233,986,468,1913,1107,1843])
(.done [1308,1918,1273]))
(.done [1933,2237,1415,1751])))))
private theorem test468d9 : verify pool buyer (upper buyer) 468 9 path468d9=true := by decide +kernel
theorem proof468d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 468 (2^9) :=
  NativeUpperPathAPI.sound inv fund test468d9
private def path52d7 : Tree := (.fork (.fork (.done [1756,968,1918,1273,1616,221,1939,1707,704])
(.done [2237,877,1459,1756,968,1918,1273,1616,221,1939,1707,704]))
(.fork (.fork (.fork (.done [1415,347,1419,606])
(.fork (.done [1415,2206,929,1030,2356,704])
(.done [1415,347,1419])))
(.done [2237,1459,1415,347,1419,606,1751]))
(.done [2222,1919,969,1757,1605,960,1083,270,704])))
private theorem test52d7 : verify pool buyer (upper buyer) 52 7 path52d7=true := by decide +kernel
theorem proof52d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 52 (2^7) :=
  NativeUpperPathAPI.sound inv fund test52d7
end CollatzConjecture.Profile31SecondForest
