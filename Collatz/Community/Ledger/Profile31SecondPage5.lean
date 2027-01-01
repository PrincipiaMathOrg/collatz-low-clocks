import Collatz.Community.Ledger.Profile31SecondForms
namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path59d9 : Tree := (.done [1632,369,1925,1518,2337,969,1757,1978,1288])
private theorem test59d9 : verify pool buyer (upper buyer) 59 9 path59d9=true := by decide +kernel
theorem proof59d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 59 (2^9) :=
  NativeUpperPathAPI.sound inv fund test59d9
private def path315d10 : Tree := (.fork (.fork (.done [1632,485,1422,1772,2216])
(.done [2092,1500,1090,705,1539,384,1039]))
(.fork (.done [635,255,2075,783,1466,1557,1041,1039])
(.fork (.fork (.done [1590,908,705,1539,2320,271])
(.done [1422,1772,1616,1539,646,1806]))
(.done [1932,2304,1604,1422,387,2216]))))
private theorem test315d10 : verify pool buyer (upper buyer) 315 10 path315d10=true := by decide +kernel
theorem proof315d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 315 (2^10) :=
  NativeUpperPathAPI.sound inv fund test315d10
private def path827d11 : Tree := (.fork (.fork (.done [1776,2020,1616,80])
(.fork (.fork (.fork (.done [1776,2020,1885,871,882,2321,80])
(.fork (.done [2237,877,1895,1620,13])
(.done [810,630,1616])))
(.fork (.done [808,705,789])
(.done [1776,2020,2056,1616])))
(.done [1590,1681,1884,116,976,2375,1041,1039])))
(.done [1776,2020,2056,1882,1961,1557,1866,2162]))
private theorem test827d11 : verify pool buyer (upper buyer) 827 11 path827d11=true := by decide +kernel
theorem proof827d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 827 (2^11) :=
  NativeUpperPathAPI.sound inv fund test827d11
private def path1851d11 : Tree := (.fork (.done [1776,2020,2056,1884,2227,1978,1083,1986])
(.fork (.done [1084,1300,1978,2162])
(.fork (.fork (.done [1632,2404,2216])
(.fork (.fork (.done [1776,2020,269,1949])
(.done [1632,2404,1467]))
(.fork (.fork (.done [2222])
(.fork (.done [1632,2404,705])
(.done [1590,908,1949])))
(.done [1632,2404,2216,122]))))
(.done [1776,2020,2056,2404,705,1039]))))
private theorem test1851d11 : verify pool buyer (upper buyer) 1851 11 path1851d11=true := by decide +kernel
theorem proof1851d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1851 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1851d11
private def path187d8 : Tree := (.done [1590,1681,1518,2337,969,1757,976,2375,830])
private theorem test187d8 : verify pool buyer (upper buyer) 187 8 path187d8=true := by decide +kernel
theorem proof187d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 187 (2^8) :=
  NativeUpperPathAPI.sound inv fund test187d8
private def path123d11 : Tree := (.fork (.done [1276,613,1222,705,2321])
(.done [236,1567,1067,1415,980,1877,251,1512,1141,693]))
private theorem test123d11 : verify pool buyer (upper buyer) 123 11 path123d11=true := by decide +kernel
theorem proof123d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 123 (2^11) :=
  NativeUpperPathAPI.sound inv fund test123d11
private def path1147d11 : Tree := (.fork (.fork (.fork (.done [1978,2320,1986])
(.fork (.fork (.done [871,1469])
(.done [1768,1820]))
(.fork (.fork (.done [871,1469])
(.done [1669,1870]))
(.done [1557,395]))))
(.fork (.done [1091,1949,2172,1510])
(.fork (.fork (.done [1978,2005])
(.fork (.done [2354])
(.done [2222])))
(.fork (.done [1978,2005,242])
(.done [2222,2381,291,2325,693])))))
(.fork (.done [2080,1908,860,1606,1978,2313,2356,2320,1986])
(.fork (.done [1276,613,117,2227,1616,271])
(.fork (.done [1161,2236,705,259,80])
(.done [1590,1681,1616,274])))))
private theorem test1147d11 : verify pool buyer (upper buyer) 1147 11 path1147d11=true := by decide +kernel
theorem proof1147d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1147 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1147d11
private def path635d10 : Tree := (.fork (.fork (.done [1276,613,705,271])
(.fork (.fork (.fork (.done [236,1567,606,2178,836,790,2174])
(.done [1276,613,705]))
(.done [236,1567,606,976,274]))
(.done [1276,613,705,274])))
(.fork (.fork (.fork (.fork (.done [1557,395,1716,1023])
(.fork (.done [705,274])
(.done [1768,479,674,23,1510])))
(.fork (.fork (.done [236,1567,283,1557,1949,1716,1023])
(.done [236,1567,475,1267,1082,2278]))
(.done [1590,1681,713,705,274])))
(.done [1161,579,854,705,271]))
(.done [1590,1681,713,1978,475,1267,1082,274])))
private theorem test635d10 : verify pool buyer (upper buyer) 635 10 path635d10=true := by decide +kernel
theorem proof635d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 635 (2^10) :=
  NativeUpperPathAPI.sound inv fund test635d10
private def path379d9 : Tree := (.fork (.fork (.done [1590,1681,713,1422,1066,1150,705,80])
(.fork (.fork (.fork (.done [2296,804,1925,1328,1234,2391])
(.fork (.done [1084,713,2178])
(.done [354,1891,705])))
(.fork (.done [1776,2020,2056,2178])
(.done [1084,713,705])))
(.done [1585,2091,705,2320,1986])))
(.fork (.fork (.fork (.done [1585,1759,705,2321])
(.done [1920,251,1512,1141]))
(.fork (.done [1776,2020,1979,705,80])
(.fork (.done [924,705,2321])
(.done [1920,251,1512,1141]))))
(.fork (.done [1920,251,1512,1141])
(.fork (.fork (.done [1920,251,1150,1091,787])
(.done [1920,251,2178]))
(.done [482,593,1331,1949])))))
private theorem test379d9 : verify pool buyer (upper buyer) 379 9 path379d9=true := by decide +kernel
theorem proof379d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 379 (2^9) :=
  NativeUpperPathAPI.sound inv fund test379d9
private def path251d8 : Tree := (.done [1590,1681,713,1360,2236,2126,1002,969,1757,1978,1288])
private theorem test251d8 : verify pool buyer (upper buyer) 251 8 path251d8=true := by decide +kernel
theorem proof251d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 251 (2^8) :=
  NativeUpperPathAPI.sound inv fund test251d8
private def path7d6 : Tree := (.fork (.fork (.fork (.fork (.done [1161,2417,1640,664,2212])
(.done [1102,664,2212]))
(.done [1402,831,2368,642,1043,80,274,1288]))
(.done [1161,211,952,1490,1832,1214,388,1640,664,2212]))
(.fork (.fork (.done [2206,616,1914,1287,1977,1978,274,1288])
(.done [2206,1365,1178,300,1039]))
(.fork (.done [2222,705,1043,80,274,1288])
(.fork (.done [783,787,883,870,705,274,1288])
(.fork (.fork (.done [2206,2256,705])
(.done [1402,831,2178]))
(.fork (.done [1760,118,1984,1178,300,385,80,274,1288])
(.fork (.fork (.done [1402,274,1288])
(.done [2216]))
(.done [1616,80,274,1288]))))))))
private theorem test7d6 : verify pool buyer (upper buyer) 7 6 path7d6=true := by decide +kernel
theorem proof7d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^6) :=
  NativeUpperPathAPI.sound inv fund test7d6
private def path39d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [783,787,704,976,274,1288])
(.done [783,787,704,690,939]))
(.fork (.done [783,787,1091,1949,460])
(.fork (.done [1161,211,2216,506,996])
(.done [783,787,870,1364]))))
(.done [2193,1688,1899,1995,507,461,801,1999,2368,642,271]))
(.fork (.done [117,2018,1959,1589,1949,460,506,1994,664,2212])
(.done [783,787,1091,1949,460,506,1994,664,2212])))
(.done [2359,1617,1402,831,705,80,274,1288]))
private theorem test39d7 : verify pool buyer (upper buyer) 39 7 path39d7=true := by decide +kernel
theorem proof39d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 39 (2^7) :=
  NativeUpperPathAPI.sound inv fund test39d7
private def path103d7 : Tree := (.fork (.fork (.done [783,787,2355,705,80,274,1288])
(.fork (.done [1964,497,1029,1402,831,705,1288])
(.done [984,2402,2000,976,1288])))
(.fork (.fork (.fork (.fork (.done [783,787,2355,976])
(.done [2222,1297,1949,1550,1194,2278,2325,976]))
(.done [783,787,1091,977,705,80,274,1288]))
(.done [2359,1617,1402]))
(.done [1964,876,2236,664,2212])))
private theorem test103d7 : verify pool buyer (upper buyer) 103 7 path103d7=true := by decide +kernel
theorem proof103d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 103 (2^7) :=
  NativeUpperPathAPI.sound inv fund test103d7
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path23d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [627,398,1148,1949])
(.done [1402,831,705]))
(.fork (.fork (.fork (.done [1467,2176,2179])
(.done [117,1589,705]))
(.done [1467,977,2005]))
(.done [627,888,1949,2178,2177,674])))
(.fork (.fork (.done [2222])
(.fork (.done [2222,1447])
(.done [960,817,1501,458])))
(.done [627,1067,888,1949])))
(.fork (.fork (.done [1402,831])
(.done [783,816]))
(.done [1402,831,1447,2046,2183,144,1949])))
(.done [2206,1365,1949,460]))
private theorem test23d7 : verify pool buyer (upper buyer) 23 7 path23d7=true := by decide +kernel
theorem proof23d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 23 (2^7) :=
  NativeUpperPathAPI.sound inv fund test23d7
private def path87d7 : Tree := (.fork (.fork (.done [783,787,1645,883,1083,1508,1617,1402,831])
(.done [2359,1082,870,1467]))
(.fork (.fork (.done [2359,2146,555,221,1939,704])
(.done [2204,883]))
(.fork (.done [783,787,1468,1978,1131,738,975,1402,831,705,2321,1986])
(.done [2359,2146,555,221,1939,870,2210,362,1617,1402,831,705,2321,2318,1986]))))
private theorem test87d7 : verify pool buyer (upper buyer) 87 7 path87d7=true := by decide +kernel
theorem proof87d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 87 (2^7) :=
  NativeUpperPathAPI.sound inv fund test87d7
private def path55d7 : Tree := (.fork (.done [783,816,1466,705])
(.fork (.fork (.fork (.fork (.done [2245,732,1402,831])
(.fork (.fork (.fork (.done [984,1203,2183,706,1039])
(.done [2191,853,2237,2288,466]))
(.done [984,1955,1466]))
(.done [2222,1273,2183,323,2285,1379,2046])))
(.done [984,102,116,1402,831,2178]))
(.done [984,102,116,1949,460,506,996]))
(.done [1402,831,2368,1398])))
private theorem test55d7 : verify pool buyer (upper buyer) 55 7 path55d7=true := by decide +kernel
theorem proof55d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 55 (2^7) :=
  NativeUpperPathAPI.sound inv fund test55d7
private def path119d8 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1402,831,2178,176])
(.done [1402,831,274,647]))
(.done [1402,831,2178,176,674]))
(.done [2216]))
(.done [1700,1130,274,1802,1986]))
(.done [1700,1130,870,705]))
private theorem test119d8 : verify pool buyer (upper buyer) 119 8 path119d8=true := by decide +kernel
theorem proof119d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 119 (2^8) :=
  NativeUpperPathAPI.sound inv fund test119d8
private def path247d9 : Tree := (.fork (.done [783,787,1091,1466,705])
(.fork (.fork (.fork (.fork (.done [2359,2146,1082,81,1805,1986])
(.fork (.fork (.done [2222,1554,674])
(.done [2204,1644]))
(.done [2222,1554,2178,836])))
(.done [2222,1554,2368,642,1371]))
(.fork (.fork (.done [984,1955,871,674])
(.done [984,1955,871,1131]))
(.done [984,1955,871,81,1805,1986])))
(.done [2359,2146,382,1586,1623])))
private theorem test247d9 : verify pool buyer (upper buyer) 247 9 path247d9=true := by decide +kernel
theorem proof247d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 247 (2^9) :=
  NativeUpperPathAPI.sound inv fund test247d9
private def path503d10 : Tree := (.fork (.fork (.fork (.done [984,888,2382,290,997])
(.fork (.fork (.done [984,888,2382,290])
(.done [2359,132,1509]))
(.done [2359,132,1617,2216])))
(.fork (.done [984,888,871,2319,384,1039])
(.fork (.done [984,888,871,506])
(.fork (.fork (.done [984,888,1949,2381])
(.fork (.done [627,2178,836])
(.done [627,2365,47,1039])))
(.done [984,888,1949,1550])))))
(.done [984,888,705]))
private theorem test503d10 : verify pool buyer (upper buyer) 503 10 path503d10=true := by decide +kernel
theorem proof503d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 503 (2^10) :=
  NativeUpperPathAPI.sound inv fund test503d10
private def path1015d10 : Tree := (.fork (.fork (.done [776,1929,67,1602,705])
(.fork (.fork (.done [627,1423,1623])
(.done [2359,2146,1706,1986]))
(.done [2359,2146,1082,2319,1986])))
(.fork (.done [2359,2146,1082,2319,1986])
(.done [2359,2146,1082,1131,1986])))
private theorem test1015d10 : verify pool buyer (upper buyer) 1015 10 path1015d10=true := by decide +kernel
theorem proof1015d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1015 (2^10) :=
  NativeUpperPathAPI.sound inv fund test1015d10
private def path15d8 : Tree := (.fork (.fork (.done [783,787,871])
(.fork (.done [2051,2048,1067,1954,769,252,1949,460,763,1194])
(.done [783,787,1272,1557,1866])))
(.fork (.fork (.fork (.done [2359,2146,2319,2320,1398])
(.done [2359,132,1617,1402,831,705,80,2158,265,1398]))
(.done [2359,2146,1082]))
(.done [783,787,2191,1605,1783,1902,814,1995,996,2325,674])))
private theorem test15d8 : verify pool buyer (upper buyer) 15 8 path15d8=true := by decide +kernel
theorem proof15d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15 (2^8) :=
  NativeUpperPathAPI.sound inv fund test15d8
private def path143d9 : Tree := (.fork (.fork (.fork (.done [984,1067,1415,705,259,80,827])
(.done [2359,132,1617,1629,2055,1949,460]))
(.done [2359,132,1617,1272,2368,1398]))
(.fork (.done [664,901])
(.fork (.fork (.fork (.done [664,1621])
(.done [984,651,2182]))
(.fork (.done [2222,1869,1446,1196])
(.done [984,481,844])))
(.done [783,787,1467]))))
private theorem test143d9 : verify pool buyer (upper buyer) 143 9 path143d9=true := by decide +kernel
theorem proof143d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 143 (2^9) :=
  NativeUpperPathAPI.sound inv fund test143d9
private def path399d9 : Tree := (.fork (.fork (.done [627,1204,2049,443,656,1949,460])
(.done [783,787,1272,705,385,1043]))
(.fork (.fork (.fork (.done [984,711,1949,460])
(.done [627,1204,1067,1415,705,259]))
(.fork (.fork (.fork (.done [2222,2393,460,997])
(.done [2222,2393,460]))
(.fork (.done [960,1984,180,2040,1371])
(.done [960,1984,180,2040,585,1371])))
(.fork (.done [627,1204,1067,1415,705,259])
(.done [984,1949,460]))))
(.fork (.fork (.fork (.done [2359,2146,139])
(.done [2359,2146,1082,1998]))
(.done [2336,1519,2288,1272,976,1288]))
(.done [969,1757,1272,705,2040,1371]))))
private theorem test399d9 : verify pool buyer (upper buyer) 399 9 path399d9=true := by decide +kernel
theorem proof399d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 399 (2^9) :=
  NativeUpperPathAPI.sound inv fund test399d9
private def path79d10 : Tree := (.fork (.fork (.fork (.done [871,1978,384,1039])
(.done [2237,715,2216,1056]))
(.done [783,787,997]))
(.fork (.done [2359,2146,384,1039])
(.fork (.done [783,787,997])
(.fork (.done [783,787,1620,1289])
(.done [2237,715,2216])))))
private theorem test79d10 : verify pool buyer (upper buyer) 79 10 path79d10=true := by decide +kernel
theorem proof79d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 79 (2^10) :=
  NativeUpperPathAPI.sound inv fund test79d10
private def path591d10 : Tree := (.fork (.fork (.done [984,1027,1423,2216])
(.fork (.done [304,1312,664,901])
(.done [2237,2068,371,2216,1862])))
(.fork (.fork (.fork (.done [2222,1447,1328,1234])
(.fork (.done [2222])
(.done [1593,809,2216,544,2215,996])))
(.done [2359,2146,1979]))
(.fork (.done [918,1094,709])
(.fork (.fork (.fork (.done [918,2178,1408,674,126,1862])
(.done [2222,1447,1557]))
(.done [918,2389]))
(.done [2359,2146,1979])))))
private theorem test591d10 : verify pool buyer (upper buyer) 591 10 path591d10=true := by decide +kernel
theorem proof591d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 591 (2^10) :=
  NativeUpperPathAPI.sound inv fund test591d10
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path335d9 : Tree := (.fork (.fork (.fork (.fork (.done [918,242,2003,1866,724,674,588,2171,208])
(.done [1593,809,1574,245,2010,1949,724]))
(.fork (.done [2359,2146])
(.fork (.fork (.done [2359,2146,724,674,692])
(.fork (.done [2237,1083,274,98,827])
(.done [2237,941,1377,2278,692])))
(.fork (.done [2237,1361,1666,976,98,827])
(.done [783,787,941,1377,2278,692])))))
(.fork (.done [2359,2146])
(.fork (.done [783,787,1620,1715,1289,1042,384,1039])
(.done [2237,715,2216,1056,2279,690,939,996]))))
(.fork (.fork (.done [2359,2146,1042,384,1039])
(.done [2224,421,1949,2178,2283]))
(.fork (.fork (.done [2114,629,2409,1402,831])
(.done [783,787,1091]))
(.done [2114,629,484,1066,1949]))))
private theorem test335d9 : verify pool buyer (upper buyer) 335 9 path335d9=true := by decide +kernel
theorem proof335d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 335 (2^9) :=
  NativeUpperPathAPI.sound inv fund test335d9
private def path207d9 : Tree := (.fork (.fork (.fork (.fork (.done [1084,1924,1949,460])
(.fork (.done [881,1789,1995,996])
(.done [2222,1979])))
(.done [984,711,2403,1067,1949,1661]))
(.fork (.done [600,1254,1954,976,1619,1289,275,384,1039])
(.done [783,787,1402,831,705,384,1039])))
(.fork (.fork (.done [1600,1360,1402,831,705,275,384,1039])
(.fork (.done [1600,1360,2216])
(.done [1604,1402,831,705])))
(.done [2359,132,1617,1402,831,705,384,1039])))
private theorem test207d9 : verify pool buyer (upper buyer) 207 9 path207d9=true := by decide +kernel
theorem proof207d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 207 (2^9) :=
  NativeUpperPathAPI.sound inv fund test207d9
private def path463d11 : Tree := (.done [2359,132,1617,1272,1041,1039])
private theorem test463d11 : verify pool buyer (upper buyer) 463 11 path463d11=true := by decide +kernel
theorem proof463d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 463 (2^11) :=
  NativeUpperPathAPI.sound inv fund test463d11
private def path1487d12 : Tree := (.done [2237,368,1633,1272,705,1039])
private theorem test1487d12 : verify pool buyer (upper buyer) 1487 12 path1487d12=true := by decide +kernel
theorem proof1487d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1487 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1487d12
private def path3535d13 : Tree := (.fork (.fork (.fork (.done [1084,484,1633,2216,437])
(.fork (.fork (.done [2359,2146,1654,1039])
(.done [2359,2146,1654,344,1371]))
(.fork (.fork (.done [2359,2146,1654,344,1371])
(.fork (.done [2359,2146,1654,1039])
(.fork (.done [918,1558,1138,1401])
(.done [2359,275,1710,1039]))))
(.done [2359,2146,1650,2367]))))
(.done [2359,2146,1043,647]))
(.fork (.fork (.done [2359,2146,1043,647])
(.fork (.done [1084,805,1949,705,2040,1039])
(.done [2359,1534,1039])))
(.fork (.done [2359,738,221,1939,1039])
(.done [1084,2409,1272,705,2040,1039]))))
private theorem test3535d13 : verify pool buyer (upper buyer) 3535 13 path3535d13=true := by decide +kernel
theorem proof3535d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3535 (2^13) :=
  NativeUpperPathAPI.sound inv fund test3535d13
private def path7631d13 : Tree := (.fork (.fork (.done [1160,1272,705,2040,344,1371])
(.fork (.fork (.done [1160,871,938])
(.done [1160,1467,1269,1288]))
(.fork (.fork (.done [1600,1213,1269,1288])
(.done [1160,871,938]))
(.fork (.fork (.done [1160,871,938])
(.done [984,2403,1269,1288]))
(.fork (.done [2114,1925,1269,1802,2321])
(.fork (.done [2408,1043,2040,1371])
(.done [1530,797,1043,2040,748,540,199,1371])))))))
(.done [2359,2146,221,1939,2319]))
private theorem test7631d13 : verify pool buyer (upper buyer) 7631 13 path7631d13=true := by decide +kernel
theorem proof7631d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7631 (2^13) :=
  NativeUpperPathAPI.sound inv fund test7631d13
private def path975d11 : Tree := (.done [2359,132,1617,1272,705,1039])
private theorem test975d11 : verify pool buyer (upper buyer) 975 11 path975d11=true := by decide +kernel
theorem proof975d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 975 (2^11) :=
  NativeUpperPathAPI.sound inv fund test975d11
private def path1999d12 : Tree := (.fork (.fork (.fork (.done [2237,811,1272,2368,1398])
(.done [2359,2146,2320,1986]))
(.fork (.fork (.done [2237,811,2216])
(.done [2359,2146,2368,1398]))
(.fork (.done [918,690,939])
(.done [2359,2146,2320,1986]))))
(.fork (.fork (.done [2224,421,460])
(.done [2359,132,1537,1938,220]))
(.fork (.fork (.done [2237,811,1272,1138,384,1039])
(.done [2237,811,2216,1406]))
(.fork (.done [627,705])
(.done [1600,1213,1949,460])))))
private theorem test1999d12 : verify pool buyer (upper buyer) 1999 12 path1999d12=true := by decide +kernel
theorem proof1999d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1999 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1999d12
private def path4047d14 : Tree := (.fork (.done [1587,137,1706,1039])
(.fork (.fork (.fork (.done [1272,1186,1371])
(.done [871,367,664,1401]))
(.fork (.done [600,1620,1039])
(.fork (.done [2204,1039])
(.done [1272,705,1039]))))
(.done [871,367,664,2212])))
private theorem test4047d14 : verify pool buyer (upper buyer) 4047 14 path4047d14=true := by decide +kernel
theorem proof4047d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4047 (2^14) :=
  NativeUpperPathAPI.sound inv fund test4047d14
private def path12239d14 : Tree := (.fork (.done [2222,367,664,2212])
(.fork (.fork (.fork (.done [2359,2146,138,408,1706,1039])
(.done [2359,2146,997]))
(.done [2237,1002,1587,408,1706,1039]))
(.fork (.done [2222,705,274,560,1039])
(.fork (.done [2222,705,384,1394,271])
(.fork (.fork (.fork (.done [2222,1041,1180])
(.done [1791,664,1943,1401]))
(.done [2222,2368,3,642,585,1371]))
(.fork (.done [1084,2065,1620,1039])
(.done [1604,1469,1039])))))))
private theorem test12239d14 : verify pool buyer (upper buyer) 12239 14 path12239d14=true := by decide +kernel
theorem proof12239d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12239 (2^14) :=
  NativeUpperPathAPI.sound inv fund test12239d14
private def path8143d13 : Tree := (.fork (.fork (.fork (.fork (.done [2222,1041,822,259,1401])
(.done [783,787,1620,1401]))
(.fork (.done [2216,2215,1718])
(.done [783,787,1620,1289,275,384,271])))
(.fork (.done [783,787,1620,1289,275,1401])
(.done [2237,1948,1620,1401])))
(.done [781,1390,1455,664,2212]))
private theorem test8143d13 : verify pool buyer (upper buyer) 8143 13 path8143d13=true := by decide +kernel
theorem proof8143d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8143 (2^13) :=
  NativeUpperPathAPI.sound inv fund test8143d13
private def path47d10 : Tree := (.fork (.fork (.fork (.done [1604,1272,705,2318,271])
(.fork (.done [1604,1272,1998,2324])
(.done [1604,1272,705,2318,274])))
(.fork (.fork (.done [779,1272,976,2377,1857])
(.done [984,1881,1272,705]))
(.fork (.done [984,1881,945,705,2318,271])
(.fork (.done [984,1881,1272,705])
(.done [2080,1995,1946])))))
(.done [720,1615,1978,1288]))
private theorem test47d10 : verify pool buyer (upper buyer) 47 10 path47d10=true := by decide +kernel
theorem proof47d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 47 (2^10) :=
  NativeUpperPathAPI.sound inv fund test47d10
private def path559d12 : Tree := (.fork (.done [1364,1978,1288])
(.fork (.fork (.fork (.done [871,977,1987,2321,80,274])
(.done [1835,1272,976]))
(.done [984,1881,1402,130,756]))
(.fork (.fork (.fork (.fork (.done [871])
(.done [1090,460]))
(.done [984,1881,1402,130,756]))
(.done [871,1508,408,1398]))
(.fork (.done [1964,1361,1402,130,756])
(.done [2224,460,2162])))))
private theorem test559d12 : verify pool buyer (upper buyer) 559 12 path559d12=true := by decide +kernel
theorem proof559d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 559 (2^12) :=
  NativeUpperPathAPI.sound inv fund test559d12
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path2607d14 : Tree := (.done [783,787,1083,1288])
private theorem test2607d14 : verify pool buyer (upper buyer) 2607 14 path2607d14=true := by decide +kernel
theorem proof2607d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2607 (2^14) :=
  NativeUpperPathAPI.sound inv fund test2607d14
private def path10799d15 : Tree := (.fork (.fork (.fork (.done [783,787,1131])
(.done [2224,1661,939,1946]))
(.done [783,787,1131,2319,80,274]))
(.fork (.done [783,787,1131,1180])
(.fork (.fork (.done [783,787,460,2162])
(.fork (.fork (.done [2224,1097,1054,1861])
(.fork (.done [1616,836])
(.fork (.done [685])
(.done [272,460]))))
(.done [2062,1525,2366,2321,80,274])))
(.done [783,787,1131,2319,80,274]))))
private theorem test10799d15 : verify pool buyer (upper buyer) 10799 15 path10799d15=true := by decide +kernel
theorem proof10799d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10799 (2^15) :=
  NativeUpperPathAPI.sound inv fund test10799d15
private def path27183d15 : Tree := (.fork (.done [783,787,1987,300,1392,1803])
(.fork (.fork (.done [1595,2326,408,2321,80,274])
(.fork (.done [2224,1097,1616,408,1371])
(.fork (.done [2359,2264,2314,16,173])
(.done [1595,1272,976,16,173]))))
(.fork (.fork (.done [2224,1097,1616,181,669,2321,80,274])
(.done [2224,1097,1616,408,80,274]))
(.done [550,1616,408,1392,1803]))))
private theorem test27183d15 : verify pool buyer (upper buyer) 27183 15 path27183d15=true := by decide +kernel
theorem proof27183d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 27183 (2^15) :=
  NativeUpperPathAPI.sound inv fund test27183d15
private def path6703d13 : Tree := (.done [2224,1097,1402,130,756])
private theorem test6703d13 : verify pool buyer (upper buyer) 6703 13 path6703d13=true := by decide +kernel
theorem proof6703d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6703 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6703d13
private def path1583d12 : Tree := (.done [783,787,1083,1288])
private theorem test1583d12 : verify pool buyer (upper buyer) 1583 12 path1583d12=true := by decide +kernel
theorem proof1583d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1583 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1583d12
private def path3631d13 : Tree := (.fork (.fork (.done [918,408,1706,385,274])
(.done [783,787,1178,2154,300,271]))
(.fork (.fork (.fork (.fork (.done [1084,1927,2216])
(.done [1084,1927,1616,900,80,274]))
(.done [783,787,1178,2154,300,271]))
(.fork (.fork (.fork (.done [918,1408,649])
(.done [2237,715,1987,2321,80,274]))
(.fork (.done [1604,1468,1180])
(.fork (.fork (.done [2224,554,1992])
(.done [272,1041,1804,80,274]))
(.done [1604,1468,2040,1371]))))
(.fork (.done [236,1202,460,1719,2214])
(.done [2224,349,1138,80,274]))))
(.done [2237,1361,1616,1043,80,274])))
private theorem test3631d13 : verify pool buyer (upper buyer) 3631 13 path3631d13=true := by decide +kernel
theorem proof3631d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3631 (2^13) :=
  NativeUpperPathAPI.sound inv fund test3631d13
private def path7727d13 : Tree := (.fork (.fork (.fork (.done [783,787,2366,1180])
(.done [2224,1202,460]))
(.fork (.fork (.done [1604,1616,1180])
(.fork (.done [2224,1879,460])
(.done [2224,1670,1147,1041,1180])))
(.fork (.fork (.done [272,1616,384,271])
(.fork (.done [2237,1096,2178,2282,1377])
(.fork (.done [2237,1096,1998])
(.done [2237,1616]))))
(.done [272,1096,460]))))
(.fork (.done [783,787,460])
(.fork (.done [871])
(.done [783,787,1998]))))
private theorem test7727d13 : verify pool buyer (upper buyer) 7727 13 path7727d13=true := by decide +kernel
theorem proof7727d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7727 (2^13) :=
  NativeUpperPathAPI.sound inv fund test7727d13
private def path303d9 : Tree := (.done [960,1533,2260,1247,1082,1617,1402,831,976,1288])
private theorem test303d9 : verify pool buyer (upper buyer) 303 9 path303d9=true := by decide +kernel
theorem proof303d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 303 (2^9) :=
  NativeUpperPathAPI.sound inv fund test303d9
private def path175d8 : Tree := (.fork (.fork (.done [2237,877,1402,831,976,1288])
(.fork (.done [2237,877,1616,1083])
(.fork (.done [1160,945,1589,2056,1949,460])
(.done [2237,877,1673,2405,1949,1620,1288]))))
(.fork (.fork (.done [871,688,1880,1027,976,1288])
(.fork (.done [871,1978,2179,1998,1722,2324])
(.fork (.fork (.fork (.done [2141,1308,664,2212,1288])
(.done [1093,787,2320,1394,271]))
(.done [871,1978,506,996,2380,674]))
(.done [871,688,1402,831,705]))))
(.done [871,688,1616,555])))
private theorem test175d8 : verify pool buyer (upper buyer) 175 8 path175d8=true := by decide +kernel
theorem proof175d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 175 (2^8) :=
  NativeUpperPathAPI.sound inv fund test175d8
private def path111d9 : Tree := (.done [960,1533,2260,1247,1288])
private theorem test111d9 : verify pool buyer (upper buyer) 111 9 path111d9=true := by decide +kernel
theorem proof111d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 111 (2^9) :=
  NativeUpperPathAPI.sound inv fund test111d9
private def path367d10 : Tree := (.fork (.fork (.done [783,787,705,1082,2319,80,274])
(.fork (.done [960,736,1797,1917,80,274])
(.fork (.done [236,1567,705,1082,1661])
(.fork (.done [960,2260,1247,1987,1039])
(.fork (.done [2359,1764,2366,2157,1039])
(.done [2359,1764,185,221,1939,1398]))))))
(.done [783,787,1273,705,1987,2319,80,274]))
private theorem test367d10 : verify pool buyer (upper buyer) 367 10 path367d10=true := by decide +kernel
theorem proof367d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 367 (2^10) :=
  NativeUpperPathAPI.sound inv fund test367d10
private def path879d10 : Tree := (.fork (.fork (.done [783,1466,1616,555,2271,1540,2319,80,274])
(.fork (.done [783,787,1082,2321,80,274])
(.fork (.done [783,787,1082])
(.done [783,787,463,2218,1377]))))
(.fork (.done [1834,2237,1949,2178,1987,2319,80,274])
(.fork (.fork (.done [783,787,704,1949,2366,1039])
(.done [783,787,1082,2319,80,274]))
(.fork (.done [783,787,1091,80,274])
(.fork (.done [2222,413,1998,1661])
(.done [2359,1130,2319]))))))
private theorem test879d10 : verify pool buyer (upper buyer) 879 10 path879d10=true := by decide +kernel
theorem proof879d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 879 (2^10) :=
  NativeUpperPathAPI.sound inv fund test879d10
private def path239d8 : Tree := (.fork (.done [960,1533,2260,1247,900])
(.done [783,787,1985,1761,1402,831,976,1288]))
private theorem test239d8 : verify pool buyer (upper buyer) 239 8 path239d8=true := by decide +kernel
theorem proof239d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 239 (2^8) :=
  NativeUpperPathAPI.sound inv fund test239d8
private def path31d10 : Tree := (.fork (.fork (.done [1450,1605,1402])
(.fork (.fork (.done [960])
(.fork (.fork (.done [1638,705,271])
(.done [960,674,726]))
(.done [984,944,976,274,1288])))
(.fork (.done [960,1083,1273,2000,460])
(.fork (.done [960,1083,705,1398])
(.done [960])))))
(.fork (.fork (.fork (.fork (.done [984,705,275])
(.done [984,976,275]))
(.done [984,705,1043]))
(.done [984,871,830]))
(.done [236,1567,976,258,1039])))
private theorem test31d10 : verify pool buyer (upper buyer) 31 10 path31d10=true := by decide +kernel
theorem proof31d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 31 (2^10) :=
  NativeUpperPathAPI.sound inv fund test31d10
private def path543d13 : Tree := (.fork (.fork (.fork (.done [1616,1032,555,274,1288])
(.done [960,2271,1398]))
(.done [1684,239,976,14,1288]))
(.fork (.fork (.done [1964,705,1051,1806])
(.fork (.done [1684,239,705,1288])
(.done [783,787,976,1288])))
(.fork (.done [960,1365,705,1288])
(.done [1684,239,976,1288]))))
private theorem test543d13 : verify pool buyer (upper buyer) 543 13 path543d13=true := by decide +kernel
theorem proof543d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 543 (2^13) :=
  NativeUpperPathAPI.sound inv fund test543d13
end CollatzConjecture.Profile31SecondForest
