import Collatz.Community.Ledger.Profile31SecondForms
namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path4639d14 : Tree := (.fork (.fork (.fork (.fork (.done [960,2320,271])
(.fork (.done [1082,2320,1039])
(.done [1430,1830,976,14,1288])))
(.done [2342,1601,1402,274,1288]))
(.fork (.fork (.fork (.done [1082,1508,1039])
(.fork (.done [1979,1508,1288])
(.done [612,976,1288])))
(.done [1090,830,274,1288]))
(.done [1684,239,2374,14,1288])))
(.done [482,906,1153,2057,705,274,1288]))
private theorem test4639d14 : verify pool buyer (upper buyer) 4639 14 path4639d14=true := by decide +kernel
theorem proof4639d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4639 (2^14) :=
  NativeUpperPathAPI.sound inv fund test4639d14
private def path12831d14 : Tree := (.fork (.fork (.done [1430,705,274,1288])
(.done [1678,2339,976,2375,1186,1371]))
(.fork (.fork (.fork (.done [1452,1009,1616,669,271])
(.fork (.done [2222,1748,900,1715,274,1288])
(.fork (.fork (.done [976,1039])
(.done [1604,1979,2320,1371]))
(.done [957,690,939,1946,1546,900,1715,274,1288]))))
(.done [451,1835,1096,1186,1371]))
(.done [960,1039])))
private theorem test12831d14 : verify pool buyer (upper buyer) 12831 14 path12831d14=true := by decide +kernel
theorem proof12831d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12831 (2^14) :=
  NativeUpperPathAPI.sound inv fund test12831d14
private def path2591d14 : Tree := (.fork (.fork (.fork (.done [984,2000,460])
(.done [1684,1446,2368,642,384,1039]))
(.fork (.done [612,1446,2374,1619])
(.done [960])))
(.done [1456,353,1402]))
private theorem test2591d14 : verify pool buyer (upper buyer) 2591 14 path2591d14=true := by decide +kernel
theorem proof2591d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2591 (2^14) :=
  NativeUpperPathAPI.sound inv fund test2591d14
private def path10783d14 : Tree := (.fork (.fork (.fork (.done [1979,2320,271])
(.fork (.fork (.done [1979,2374,563,2376])
(.done [1979,830]))
(.fork (.done [1082,1990,274,1288])
(.fork (.done [1090,1446,2374,14,1990])
(.done [1160,549,1402])))))
(.done [984,295,871,2320,385,643,265,1398]))
(.fork (.fork (.fork (.fork (.done [1322,690,939,2162])
(.done [1322,398,705]))
(.fork (.fork (.done [1322,1789,1623,2162])
(.done [1322,398,705]))
(.done [1322,1825,2000,460,1548])))
(.done [1979,870,705,1990]))
(.done [2305,2035,1402])))
private theorem test10783d14 : verify pool buyer (upper buyer) 10783 14 path10783d14=true := by decide +kernel
theorem proof10783d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10783 (2^14) :=
  NativeUpperPathAPI.sound inv fund test10783d14
private def path6687d15 : Tree := (.fork (.fork (.done [2222,2179,2368,642,1043,274,1288])
(.fork (.done [1632,1870,1474,274,1288])
(.fork (.done [516,471,1616,1394,271])
(.fork (.done [960,1083,1616,1039])
(.done [1684,705,1039])))))
(.fork (.fork (.done [772,1115,60,460,1548,2320,259,274,1288])
(.done [2222,2179,1186,584,1371]))
(.fork (.done [468,871,882,1505,1051,1806])
(.done [2222,2179,1041,1804,1043,274,1288]))))
private theorem test6687d15 : verify pool buyer (upper buyer) 6687 15 path6687d15=true := by decide +kernel
theorem proof6687d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6687 (2^15) :=
  NativeUpperPathAPI.sound inv fund test6687d15
private def path23071d15 : Tree := (.fork (.fork (.fork (.fork (.done [236,1567,705,274,1288])
(.fork (.done [2222,344,1371])
(.done [960,1400,2376])))
(.fork (.done [2222,586,1619])
(.fork (.done [960,541,1371])
(.done [960,1083,543,1400,2376]))))
(.fork (.done [783,787,586,1619])
(.done [2305,2078,1096,2000,1474,1857,901,1400,2376])))
(.done [236,1567,1198,2368,642,1043,274,1288]))
private theorem test23071d15 : verify pool buyer (upper buyer) 23071 15 path23071d15=true := by decide +kernel
theorem proof23071d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 23071 (2^15) :=
  NativeUpperPathAPI.sound inv fund test23071d15
private def path14879d14 : Tree := (.fork (.fork (.done [1742,1241,1041,1804,1043,274,1288])
(.done [236,1567,976,2375,1041,385,1043,274,1288]))
(.done [236,1567,976,2375,2368,642,1043,274,1288]))
private theorem test14879d14 : verify pool buyer (upper buyer) 14879 14 path14879d14=true := by decide +kernel
theorem proof14879d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14879 (2^14) :=
  NativeUpperPathAPI.sound inv fund test14879d14
private def path1567d12 : Tree := (.fork (.fork (.fork (.done [2224,1567,1364,2207,1616,221,1939,2320,384,1039])
(.fork (.fork (.done [2224,1567,705])
(.fork (.fork (.done [543])
(.done [2359,384,1398]))
(.fork (.fork (.done [2359,384,1371])
(.fork (.done [1776,466,690,939])
(.done [2359])))
(.done [2359,1039]))))
(.done [2224,1567,705,14,258,1039])))
(.done [2359,555,2320,271]))
(.done [1160,952,1932,2078,1616,1032,555,2320,385,1043,274,1288]))
private theorem test1567d12 : verify pool buyer (upper buyer) 1567 12 path1567d12=true := by decide +kernel
theorem proof1567d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1567 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1567d12
private def path3615d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [984,705,1369,1398])
(.done [984,705,1369,259,274,1288]))
(.done [984,705,1369,1989,1805,1039]))
(.done [984,871,2320,271]))
(.done [984,871,2320,259,274,1288]))
(.done [2224,1567,871,2320,385,1043,274,1288]))
(.fork (.fork (.done [2224,1567,976,1619])
(.fork (.done [984,871,2320,2323,1619])
(.fork (.done [984,871,2320,385,1473,1398])
(.done [984,399,690,939]))))
(.done [236,1567,705,586,1619])))
private theorem test3615d13 : verify pool buyer (upper buyer) 3615 13 path3615d13=true := by decide +kernel
theorem proof3615d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3615 (2^13) :=
  NativeUpperPathAPI.sound inv fund test3615d13
private def path7711d13 : Tree := (.fork (.done [984,871,2320,385,1043,274,1288])
(.fork (.fork (.done [1160,2190,1979,2320,265,1398])
(.done [2359,1033]))
(.fork (.done [716,715,1979,2320,1368,274,1288])
(.fork (.fork (.done [2344,925,1616])
(.done [913,1686,1477,2282,1269,587,1715,901]))
(.done [2222,2178,2320,265,1398])))))
private theorem test7711d13 : verify pool buyer (upper buyer) 7711 13 path7711d13=true := by decide +kernel
theorem proof7711d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7711 (2^13) :=
  NativeUpperPathAPI.sound inv fund test7711d13
private def path287d9 : Tree := (.fork (.fork (.fork (.fork (.done [960,870,976,14,1288])
(.fork (.fork (.fork (.done [1160,699,2127,1402,1859,900,1856,1942])
(.done [960,1875,1557,2274,1806]))
(.done [2222,920,1041,822,1288]))
(.done [960,870,976,1288])))
(.done [960,870,705,274,1288]))
(.done [783,1466,705,1043,274,1288]))
(.fork (.fork (.done [960,870,705,1043,274,1288])
(.done [1900,2080,664]))
(.done [960,870,705,1039])))
private theorem test287d9 : verify pool buyer (upper buyer) 287 9 path287d9=true := by decide +kernel
theorem proof287d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 287 (2^9) :=
  NativeUpperPathAPI.sound inv fund test287d9
private def path159d9 : Tree := (.fork (.fork (.fork (.fork (.done [984,1955,976,1619])
(.done [1402,831,1178,300,1039]))
(.done [1402,831,1041,1804,1043,274,1288]))
(.fork (.done [1616,1032,555,2320,259,274,1288])
(.fork (.done [1402,831,1041,1804,1043,258,271])
(.done [1616,1032,555,2320,1043,258,271]))))
(.fork (.done [1402,831,1178,300,1039])
(.fork (.done [1402])
(.fork (.done [1616,271])
(.fork (.fork (.fork (.done [1616])
(.done [772,1115,460]))
(.done [1616,1288]))
(.done [1402,831,1041,259,274,1288]))))))
private theorem test159d9 : verify pool buyer (upper buyer) 159 9 path159d9=true := by decide +kernel
theorem proof159d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 159 (2^9) :=
  NativeUpperPathAPI.sound inv fund test159d9
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path415d10 : Tree := (.fork (.fork (.fork (.done [984,398,1566,2000,460,1620,901])
(.done [984,398,1566,2000,460]))
(.fork (.fork (.done [2216,763,997,507,1620,901])
(.fork (.done [272,117,1661,274,1288])
(.done [2206,1365,2368,642,1043,274,1288])))
(.fork (.done [1418,346,1949,460])
(.fork (.done [783,787,690,939,1620,901])
(.done [984,228,335,705,2321])))))
(.done [1616,1032,555]))
private theorem test415d10 : verify pool buyer (upper buyer) 415 10 path415d10=true := by decide +kernel
theorem proof415d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 415 (2^10) :=
  NativeUpperPathAPI.sound inv fund test415d10
private def path927d10 : Tree := (.fork (.done [1616,1032,555,1288])
(.fork (.done [1616,1032,555])
(.fork (.fork (.done [1616,1032,555,1178,300,1039])
(.done [1402,831,2000,460,2162]))
(.fork (.fork (.done [2222,920,395,1178,300,1039])
(.done [783,787,1288]))
(.fork (.fork (.done [1081,1365,2368,642,1988,1043,274,1288])
(.fork (.done [1616,1288])
(.fork (.done [2216])
(.done [2350,2368,1398]))))
(.fork (.done [1616,1032,555,1178,300,1039])
(.done [1616,1288])))))))
private theorem test927d10 : verify pool buyer (upper buyer) 927 10 path927d10=true := by decide +kernel
theorem proof927d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 927 (2^10) :=
  NativeUpperPathAPI.sound inv fund test927d10
private def path95d14 : Tree := (.fork (.done [984,2313,537,1616,1288,1807,647])
(.fork (.fork (.fork (.done [984,1296,1748])
(.fork (.done [783,986,1623])
(.fork (.done [1787,867,705,1986])
(.done [783,2047,1378,2278]))))
(.fork (.done [783,1288,1943,901,565,1992])
(.done [783,1466,705,1986])))
(.fork (.fork (.fork (.fork (.fork (.done [783,723,271])
(.done [783,203,1811]))
(.done [783,203,887,1992]))
(.done [783,2321,668,1326,271]))
(.fork (.done [783,203,1811])
(.done [1160,273,664,1943,901])))
(.done [1279,2243,705,1986]))))
private theorem test95d14 : verify pool buyer (upper buyer) 95 14 path95d14=true := by decide +kernel
theorem proof95d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 95 (2^14) :=
  NativeUpperPathAPI.sound inv fund test95d14
private def path8287d14 : Tree := (.fork (.done [783,1466,705,1986])
(.fork (.fork (.fork (.fork (.fork (.done [368,1633,2216])
(.done [2222,1716,2277,141,1811]))
(.done [783,723]))
(.fork (.fork (.done [783,739,560,271])
(.done [783,1615,258,271]))
(.done [918,243,1716,2277,141,1811])))
(.done [1160,635,705,271]))
(.done [2359,2146,2320,1046,54,271])))
private theorem test8287d14 : verify pool buyer (upper buyer) 8287 14 path8287d14=true := by decide +kernel
theorem proof8287d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8287 (2^14) :=
  NativeUpperPathAPI.sound inv fund test8287d14
private def path4191d13 : Tree := (.fork (.done [984,2402,1773,1066,705,1986])
(.fork (.fork (.fork (.fork (.fork (.done [125,1616,2321,2318,1541,271])
(.fork (.done [125,1616,1042,1988,271])
(.done [125,1616,1543,2161])))
(.done [918,243,1661,1654,271]))
(.fork (.done [1259,1616,1042,1988,271])
(.done [1787,125,1616,2321,1991,1656,827])))
(.fork (.fork (.done [125,1616,258,344,271])
(.done [125,1616,1042,271]))
(.done [866,2305,1616,1042,1988,271])))
(.done [2359,2146,258,271])))
private theorem test4191d13 : verify pool buyer (upper buyer) 4191 13 path4191d13=true := by decide +kernel
theorem proof4191d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4191 (2^13) :=
  NativeUpperPathAPI.sound inv fund test4191d13
private def path2143d12 : Tree := (.fork (.fork (.fork (.fork (.done [783,787,1082,2321,271])
(.done [2359,2146,271]))
(.done [1931,856,705,789]))
(.fork (.done [2359,2146,271])
(.done [783,787,1082,2321,271])))
(.fork (.fork (.done [2033,170,1325,1623])
(.fork (.fork (.fork (.done [918,243,2384,1729])
(.done [2033,366]))
(.done [2033,1402,831,674]))
(.done [1160,1282,1273,2000,460])))
(.fork (.done [783,787,871,1082,2321,1051,1806,1289])
(.done [1160,635,871,1082,460]))))
private theorem test2143d12 : verify pool buyer (upper buyer) 2143 12 path2143d12=true := by decide +kernel
theorem proof2143d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2143 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2143d12
private def path1119d11 : Tree := (.fork (.fork (.done [2359,2146,1032,555,2321,1039])
(.done [2359,2146,1039]))
(.fork (.fork (.fork (.done [984,1082,2321,1398])
(.done [705,1398]))
(.fork (.fork (.done [976,1713,1289])
(.done [2222,1875,1041,385,271]))
(.fork (.done [1160,705,1398])
(.done [984,1082,2321,1398]))))
(.done [783,787,1032,555,1042,271])))
private theorem test1119d11 : verify pool buyer (upper buyer) 1119 11 path1119d11=true := by decide +kernel
theorem proof1119d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1119 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1119d11
private def path607d10 : Tree := (.fork (.fork (.done [627,1355,334,229,705,1986])
(.done [2359,132,1083,2179,1041,259]))
(.fork (.fork (.fork (.done [870,1273,2000,1042,265,1398])
(.fork (.fork (.done [960,1917])
(.done [2079,1616,675,2278,2169,648]))
(.fork (.done [2079,2216])
(.done [2079,1616,1802,1986]))))
(.fork (.fork (.fork (.fork (.done [2222,1624,460])
(.fork (.done [2079,1616,2000,2278])
(.fork (.done [984,1195,1025])
(.done [783]))))
(.done [984,1042,265,1398]))
(.done [1978,1042,384,271]))
(.done [1259,2079,1616,1802,1986])))
(.done [2359,2146,1032,555,1042,271])))
private theorem test607d10 : verify pool buyer (upper buyer) 607 10 path607d10=true := by decide +kernel
theorem proof607d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 607 (2^10) :=
  NativeUpperPathAPI.sound inv fund test607d10
private def path351d9 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1616,1082,555])
(.done [984,1955,2000,460,288,2166]))
(.done [1616,870,705,1541,2319,1039]))
(.fork (.done [2359,2146,1032,555])
(.done [1623,2162,1749,460,288,2166])))
(.done [2359,2146,1032,555,1039]))
(.fork (.fork (.done [871,258,822,271])
(.done [2359,2146,1032,555,271]))
(.done [1616,1042,265,1398])))
private theorem test351d9 : verify pool buyer (upper buyer) 351 9 path351d9=true := by decide +kernel
theorem proof351d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 351 (2^9) :=
  NativeUpperPathAPI.sound inv fund test351d9
private def path223d9 : Tree := (.fork (.fork (.fork (.fork (.done [960,870,705,1540,2319,2320,1039])
(.done [2222,1041,1394,271]))
(.fork (.fork (.fork (.done [2222,1041,271])
(.done [2222,2177,1553]))
(.fork (.done [1279,2071,2191,2216,1720,1862])
(.fork (.done [960,1039])
(.done [2222,693,2169,648,1862]))))
(.fork (.done [2222,1041,271])
(.done [2222,1041,1986]))))
(.fork (.fork (.done [783,787,1091])
(.fork (.done [960,1131,2320,1039])
(.fork (.done [783,787,1091,1998,1722,2279])
(.fork (.done [871])
(.done [960,555,1986])))))
(.done [2224,1567,705,1540,2319,2320,1039])))
(.done [984,1881,368,1633,1402,831,1041,1039]))
private theorem test223d9 : verify pool buyer (upper buyer) 223 9 path223d9=true := by decide +kernel
theorem proof223d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 223 (2^9) :=
  NativeUpperPathAPI.sound inv fund test223d9
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path479d9 : Tree := (.fork (.fork (.done [2222,2179,1041,1039])
(.done [2222,1979]))
(.fork (.fork (.done [1616])
(.done [2359,2146,1032,555,1986]))
(.done [1402,831,1998,800,460])))
private theorem test479d9 : verify pool buyer (upper buyer) 479 9 path479d9=true := by decide +kernel
theorem proof479d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 479 (2^9) :=
  NativeUpperPathAPI.sound inv fund test479d9
private def path63d8 : Tree := (.fork (.done [1638,2075,2336,1519,1616,363,2211,80,274,1288])
(.fork (.done [2359,2146,363,2211,80,274,1288])
(.done [1442,320,1466,705,274,1288])))
private theorem test63d8 : verify pool buyer (upper buyer) 63 8 path63d8=true := by decide +kernel
theorem proof63d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 63 (2^8) :=
  NativeUpperPathAPI.sound inv fund test63d8
private def path191d11 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [783,787,573,2000,1716])
(.done [783,787,80,2158,1472,1398]))
(.fork (.fork (.fork (.done [1160,1230,1267,271])
(.done [450,701,94]))
(.done [614,2307,2135,1186,1371]))
(.done [783,787,80,274])))
(.done [783,787,1042,265,1398]))
(.done [984,1881,1760,1984,80,2158,271]))
(.done [783,787,1091,1041,1804,271]))
(.done [984,1881,1402,831,1041,1039]))
private theorem test191d11 : verify pool buyer (upper buyer) 191 11 path191d11=true := by decide +kernel
theorem proof191d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 191 (2^11) :=
  NativeUpperPathAPI.sound inv fund test191d11
private def path1215d13 : Tree := (.fork (.fork (.done [2222,412,695,80,274,1288])
(.fork (.fork (.done [1678,417,1042,271])
(.fork (.done [2124,2347,664])
(.done [1442,320,80,1991,645,827])))
(.done [1776,999,871,1041,1039])))
(.fork (.fork (.done [2124,2347,664])
(.fork (.fork (.done [664,2158,1986])
(.fork (.fork (.done [1442,1373,1986])
(.done [918,1373,827]))
(.done [918,461,1716,1809])))
(.done [1160,814,664,1991,827])))
(.done [1160,1735,2188,1041,1039])))
private theorem test1215d13 : verify pool buyer (upper buyer) 1215 13 path1215d13=true := by decide +kernel
theorem proof1215d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1215 (2^13) :=
  NativeUpperPathAPI.sound inv fund test1215d13
private def path5311d14 : Tree := (.done [984,143,573,2010,1041,1039])
private theorem test5311d14 : verify pool buyer (upper buyer) 5311 14 path5311d14=true := by decide +kernel
theorem proof5311d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5311 (2^14) :=
  NativeUpperPathAPI.sound inv fund test5311d14
private def path13503d15 : Tree := (.fork (.done [783,787,1984,1042,271])
(.fork (.done [1587,1534,80,274,1288])
(.fork (.done [1593,882,1294,12,53,200,1190])
(.done [1616,1807,1050,1991,1398]))))
private theorem test13503d15 : verify pool buyer (upper buyer) 13503 15 path13503d15=true := by decide +kernel
theorem proof13503d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13503 (2^15) :=
  NativeUpperPathAPI.sound inv fund test13503d15
private def path29887d16 : Tree := (.fork (.fork (.done [1280,1435,1083,80,1991,2161])
(.fork (.done [1587,1534,1042,271])
(.fork (.fork (.fork (.done [1616])
(.done [2224,1560,1550,902]))
(.fork (.fork (.done [1616])
(.done [627,2000,1550,902]))
(.done [627,1944,488])))
(.fork (.done [1616])
(.done [516,1643,664,434])))))
(.fork (.fork (.fork (.done [1616,561,1373,1398])
(.done [627,2000,1408]))
(.fork (.done [984,143,1998,1722])
(.fork (.done [1311,1086,1616])
(.done [627,2000,1408]))))
(.done [783,787])))
private theorem test29887d16 : verify pool buyer (upper buyer) 29887 16 path29887d16=true := by decide +kernel
theorem proof29887d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29887 (2^16) :=
  NativeUpperPathAPI.sound inv fund test29887d16
private def path62655d16 : Tree := (.fork (.done [689,2209,1042,271])
(.done [783,787,555,80,1991,2161]))
private theorem test62655d16 : verify pool buyer (upper buyer) 62655 16 path62655d16=true := by decide +kernel
theorem proof62655d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 62655 (2^16) :=
  NativeUpperPathAPI.sound inv fund test62655d16
private def path3263d12 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [783,787,1986])
(.fork (.done [984,1881,1623])
(.done [918,1867,80])))
(.fork (.done [627,2014,651,80])
(.done [984,1881,1623])))
(.done [918,460,2168,1042,1986]))
(.fork (.done [960,1366,1984,80,1991,1398])
(.done [450,1343,1623])))
(.done [783,787,883,1041,1039]))
private theorem test3263d12 : verify pool buyer (upper buyer) 3263 12 path3263d12=true := by decide +kernel
theorem proof3263d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3263 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3263d12
private def path703d10 : Tree := (.fork (.done [606,1273,705,1398])
(.fork (.fork (.done [1442,1466,705,275,81,2322,1039])
(.fork (.done [1402,831,705])
(.fork (.fork (.done [783,787,976,1288,1807,1050,647])
(.done [1442,1978,1550]))
(.fork (.done [2216,1720])
(.done [987,1954,976,275,1991,1398])))))
(.fork (.fork (.done [783,787,1083,1042,1805,1039])
(.done [1442,1466,1998,800,460]))
(.fork (.fork (.done [1616,1172,2211])
(.done [1442,1466,1469]))
(.done [1402,831,705,2321,1398])))))
private theorem test703d10 : verify pool buyer (upper buyer) 703 10 path703d10=true := by decide +kernel
theorem proof703d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 703 (2^10) :=
  NativeUpperPathAPI.sound inv fund test703d10
private def path447d10 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [354,1633,1998,693,290])
(.done [960,1366,1978,2322,1039]))
(.done [1442,320,1466,705]))
(.done [1442,320,1466,1998,1722]))
(.fork (.fork (.done [2222,1042,384,1039])
(.done [2222,1042,384,1986]))
(.done [1616,1939,274,1288,901])))
(.done [960,1366,1797,1917]))
(.fork (.fork (.done [960,1366,1978,258,271])
(.done [984,1273,705,2321,2318,1986]))
(.fork (.done [1160,273,2237,705,2040,1398])
(.done [2222,1082]))))
private theorem test447d10 : verify pool buyer (upper buyer) 447 10 path447d10=true := by decide +kernel
theorem proof447d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 447 (2^10) :=
  NativeUpperPathAPI.sound inv fund test447d10
private def path959d10 : Tree := (.fork (.fork (.fork (.fork (.done [1320,594,1272,80,1188,248])
(.done [1160,273,1783,2216]))
(.fork (.done [783,787])
(.done [783,787,1978,80,1288,2376,1942,1401])))
(.fork (.done [1931,2075,969,1757,80,274,1288,1188,248])
(.done [482,906,1885,945,80,274,39,1188,248])))
(.done [1402,831,2374,1188,248]))
private theorem test959d10 : verify pool buyer (upper buyer) 959 10 path959d10=true := by decide +kernel
theorem proof959d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 959 (2^10) :=
  NativeUpperPathAPI.sound inv fund test959d10
private def path127d10 : Tree := (.done [2359,2146,1617,871,2321,1398])
private theorem test127d10 : verify pool buyer (upper buyer) 127 10 path127d10=true := by decide +kernel
theorem proof127d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 127 (2^10) :=
  NativeUpperPathAPI.sound inv fund test127d10
private def path639d12 : Tree := (.fork (.done [783,787,2178,1620])
(.fork (.done [984,882,2321,827])
(.fork (.done [783,787,2178,2321,1986])
(.done [2359,2146,1986]))))
private theorem test639d12 : verify pool buyer (upper buyer) 639 12 path639d12=true := by decide +kernel
theorem proof639d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 639 (2^12) :=
  NativeUpperPathAPI.sound inv fund test639d12
private def path2687d12 : Tree := (.fork (.fork (.fork (.fork (.done [960,1982,1978,80,1986])
(.done [871,882,1986]))
(.fork (.done [984,506,996])
(.done [2204,1644])))
(.done [1078,664,2212]))
(.fork (.fork (.done [2204,1444,1649,2321])
(.done [984,2337,1478,921,1620,2212]))
(.fork (.fork (.fork (.fork (.done [783,458,900,2212])
(.done [783,458,2321]))
(.done [984,1519,1402,1392,393,1179]))
(.fork (.done [960,1982,1978,2321])
(.done [783,458,2178,900,2212])))
(.done [984,1519,705,1986]))))
private theorem test2687d12 : verify pool buyer (upper buyer) 2687 12 path2687d12=true := by decide +kernel
theorem proof2687d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2687 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2687d12
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path1663d12 : Tree := (.fork (.fork (.fork (.done [984,1881,974,1978,1042,1986])
(.done [2224,570,870,1249]))
(.done [1324,448,705,1398]))
(.done [1279,2243,1451,705,1986]))
private theorem test1663d12 : verify pool buyer (upper buyer) 1663 12 path1663d12=true := by decide +kernel
theorem proof1663d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1663 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1663d12
private def path3711d13 : Tree := (.fork (.done [1324,448,705,1986])
(.fork (.done [868,664])
(.fork (.fork (.fork (.done [960,1080,80,1806,163])
(.done [2359,2146,1986]))
(.fork (.done [2081,548,705])
(.done [984,1150,1274,1186,1371])))
(.done [2222,2179,2368,1989,1398]))))
private theorem test3711d13 : verify pool buyer (upper buyer) 3711 13 path3711d13=true := by decide +kernel
theorem proof3711d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3711 (2^13) :=
  NativeUpperPathAPI.sound inv fund test3711d13
private def path7807d13 : Tree := (.fork (.done [783,787,870,778,2140,1078,664])
(.fork (.fork (.fork (.done [1103,705,1986])
(.fork (.done [2222,2320,80,274,1288,1807,647])
(.done [960,1367,1398])))
(.fork (.fork (.done [1776,2374,1990,1398])
(.fork (.fork (.done [1776,2374])
(.fork (.done [1776,882,1990,827])
(.done [1442,1661,760])))
(.done [1776,870,705,1986])))
(.done [1776,2374,274,1288,1807,647])))
(.fork (.fork (.done [2204,1745,1623])
(.fork (.done [2222,2320])
(.done [2359,2146])))
(.done [1641,2192,705,1986]))))
private theorem test7807d13 : verify pool buyer (upper buyer) 7807 13 path7807d13=true := by decide +kernel
theorem proof7807d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7807 (2^13) :=
  NativeUpperPathAPI.sound inv fund test7807d13
private def path383d10 : Tree := (.fork (.done [960,1984,2321,1398])
(.fork (.fork (.fork (.fork (.done [705,1039])
(.done [1249]))
(.fork (.fork (.done [1249])
(.fork (.fork (.done [871,1083,258,1039])
(.done [705,1039]))
(.fork (.fork (.fork (.done [705,1039])
(.done [960,1984,1856]))
(.done [1249,275,1397,1039]))
(.done [871,900,1942]))))
(.fork (.done [871,1083,258,1039])
(.done [705,1039]))))
(.fork (.done [960,820,1083,258,1039])
(.done [705,1039])))
(.done [871,1990,274,1288])))
private theorem test383d10 : verify pool buyer (upper buyer) 383 10 path383d10=true := by decide +kernel
theorem proof383d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 383 (2^10) :=
  NativeUpperPathAPI.sound inv fund test383d10
private def path895d10 : Tree := (.fork (.fork (.fork (.fork (.done [960,1080,2321,1398])
(.done [2078,1258,976,2375,2274,1051,1806]))
(.done [705,1804,1043,80,274,1288]))
(.done [783,787,2179,2368,1989,1398]))
(.fork (.done [960,1978,2321,1398])
(.fork (.fork (.done [783,2355,976])
(.done [2204,2203,705,81,2377]))
(.done [1442,89,532,1625,2368,1989,1398]))))
private theorem test895d10 : verify pool buyer (upper buyer) 895 10 path895d10=true := by decide +kernel
theorem proof895d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 895 (2^10) :=
  NativeUpperPathAPI.sound inv fund test895d10
private def path255d8 : Tree := (.fork (.fork (.done [1028,496,689,2256,258,271])
(.done [1028,496,705,1986]))
(.fork (.fork (.done [984,1881,1700,2211,80,274,1288])
(.done [783,787,705,1986,80,274,1288]))
(.fork (.fork (.fork (.fork (.done [664,1856,1288])
(.done [984,1881,871,1661,258,271]))
(.done [984,1881,1700,2211,258,271]))
(.fork (.done [984,1881,1616,2319,258,271])
(.done [783,787,705,2319,258,271])))
(.fork (.fork (.fork (.done [984,1881,1402,831,1186,1371])
(.done [482,1775,1955,705,1398]))
(.done [627,2052,1067,705,259,80,274,1288]))
(.done [984,1881,1700,2211,80,274,1288])))))
private theorem test255d8 : verify pool buyer (upper buyer) 255 8 path255d8=true := by decide +kernel
theorem proof255d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 255 (2^8) :=
  NativeUpperPathAPI.sound inv fund test255d8
end CollatzConjecture.Profile31SecondForest
