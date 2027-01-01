import Collatz.Community.Ledger.Profile31SecondForms
namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path4594d13 : Tree := (.fork (.fork (.done [1785,974,1508])
(.fork (.done [783,787,1550,976])
(.done [600,2107,1623,976])))
(.done [1785,974,1508,1039]))
private theorem test4594d13 : verify pool buyer (upper buyer) 4594 13 path4594d13=true := by decide +kernel
theorem proof4594d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4594 (2^13) :=
  NativeUpperPathAPI.sound inv fund test4594d13
private def path2546d13 : Tree := (.done [783,787,1091,1266,539,474,1039])
private theorem test2546d13 : verify pool buyer (upper buyer) 2546 13 path2546d13=true := by decide +kernel
theorem proof2546d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2546 (2^13) :=
  NativeUpperPathAPI.sound inv fund test2546d13
private def path6642d14 : Tree := (.fork (.fork (.done [2222,2318,80,645,827])
(.fork (.fork (.done [960,1347,2320,1180])
(.fork (.fork (.done [918,2178,462,976,271])
(.done [960,1347,2318,271]))
(.done [1783,2368,264,1398])))
(.fork (.done [960,1347,2318,271])
(.done [2222,1446,2387,976,271]))))
(.fork (.fork (.done [960,1347,2318,259,80,271])
(.done [783,816,2093,271]))
(.done [2359,132,2146,976,271])))
private theorem test6642d14 : verify pool buyer (upper buyer) 6642 14 path6642d14=true := by decide +kernel
theorem proof6642d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6642 (2^14) :=
  NativeUpperPathAPI.sound inv fund test6642d14
private def path14834d14 : Tree := (.fork (.done [2222,1273,1402,829,645,827])
(.fork (.fork (.done [2222,2318,271])
(.fork (.done [1935,2382,274,1802,1393,2367,271])
(.fork (.done [1935,2382,274,558,43,271])
(.done [1783,974,80,645,43,271]))))
(.fork (.fork (.done [2222,2318,258,1398])
(.fork (.done [2222,2318,271])
(.fork (.done [2222,2317,916,1706,1137,1986,271])
(.done [2222,2320,1986,271]))))
(.fork (.done [2222,2318,271])
(.done [2222,2320,1986,271])))))
private theorem test14834d14 : verify pool buyer (upper buyer) 14834 14 path14834d14=true := by decide +kernel
theorem proof14834d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14834 (2^14) :=
  NativeUpperPathAPI.sound inv fund test14834d14
private def path1522d12 : Tree := (.fork (.fork (.fork (.done [1783,2206,1365,81,258,1039])
(.fork (.done [783,1317,664,271])
(.done [1920,251,1667,2318,1652,1039])))
(.done [1783,2206,1365,271]))
(.fork (.fork (.fork (.done [1920,69,1616,81,258,642,1039])
(.done [1920,69,1616,738,1508,99,274,271]))
(.fork (.fork (.done [783,787,1550,1138,271])
(.done [783,1840,1745,81,258,642,1039]))
(.done [2222,1273,1587,555,271])))
(.fork (.fork (.done [1920,69,2216,1138,752,271])
(.fork (.done [783,1317,664,1807])
(.done [783,787,801,645,99,271])))
(.done [2222,1273,1587,555,271]))))
private theorem test1522d12 : verify pool buyer (upper buyer) 1522 12 path1522d12=true := by decide +kernel
theorem proof1522d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1522 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1522d12
private def path3570d12 : Tree := (.fork (.fork (.fork (.done [783,787,460,645,827])
(.fork (.done [783,787,1269,977,645,827])
(.done [2222,1273,1616,1648,645,827])))
(.fork (.done [2222,1273,1623,645,827])
(.fork (.fork (.done [772,2177,645,827])
(.done [783,787,1269,271]))
(.done [783,787,460,645,827]))))
(.fork (.done [296,1578,1932,2368,80,645,827])
(.fork (.done [1783,2206,1110,1039])
(.done [779,1578,1932,1041,1804,259,80,645,827]))))
private theorem test3570d12 : verify pool buyer (upper buyer) 3570 12 path3570d12=true := by decide +kernel
theorem proof3570d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3570 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3570d12
private def path1010d12 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [2204,993,997,530,271])
(.done [783,787,2382,1807]))
(.done [1450,1616,997,1807]))
(.fork (.done [1593,1605,664,271])
(.fork (.done [1593,1082,1916,271])
(.done [1593,627,997,1249,1619,303,271]))))
(.done [772,774,2169,2318,1807]))
(.fork (.done [2359,1703,1707,180,271])
(.done [783,787,2382,2168,2318,271])))
private theorem test1010d12 : verify pool buyer (upper buyer) 1010 12 path1010d12=true := by decide +kernel
theorem proof1010d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1010 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1010d12
private def path3058d14 : Tree := (.fork (.fork (.done [772,2374,267,1807])
(.fork (.done [2359,1703,1807])
(.fork (.fork (.done [460,1807])
(.fork (.done [1091,1240,2368,1039])
(.done [1922,1378,674,1807])))
(.done [460,506,1807]))))
(.done [772,2389,2318,271]))
private theorem test3058d14 : verify pool buyer (upper buyer) 3058 14 path3058d14=true := by decide +kernel
theorem proof3058d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3058 (2^14) :=
  NativeUpperPathAPI.sound inv fund test3058d14
private def path11250d14 : Tree := (.fork (.fork (.fork (.fork (.done [772,2374,267,1807])
(.done [2359,555,271]))
(.fork (.fork (.done [772,2324,18,1807])
(.done [1920,1446,1266,1508,271]))
(.fork (.done [2204,1746,2095,54,271])
(.done [956,1462,104,84,1986,271]))))
(.fork (.done [772,2374,267,1807])
(.done [1593,1954,1203,2318,271])))
(.fork (.done [783,787,1269,586,1619,303,1807])
(.done [1593,1415,2318,271])))
private theorem test11250d14 : verify pool buyer (upper buyer) 11250 14 path11250d14=true := by decide +kernel
theorem proof11250d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11250 (2^14) :=
  NativeUpperPathAPI.sound inv fund test11250d14
private def path7154d14 : Tree := (.done [783,787,1091,1266,1508,271])
private theorem test7154d14 : verify pool buyer (upper buyer) 7154 14 path7154d14=true := by decide +kernel
theorem proof7154d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7154 (2^14) :=
  NativeUpperPathAPI.sound inv fund test7154d14
private def path15346d15 : Tree := (.done [772,94,1545,976,1807])
private theorem test15346d15 : verify pool buyer (upper buyer) 15346 15 path15346d15=true := by decide +kernel
theorem proof15346d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15346 (2^15) :=
  NativeUpperPathAPI.sound inv fund test15346d15
private def path31730d16 : Tree := (.fork (.fork (.done [1269,303,1807])
(.done [1269,271]))
(.fork (.fork (.done [1269,303,1807])
(.done [460,2166,1400,753,303,1807]))
(.done [482,1775,81,1371])))
private theorem test31730d16 : verify pool buyer (upper buyer) 31730 16 path31730d16=true := by decide +kernel
theorem proof31730d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 31730 (2^16) :=
  NativeUpperPathAPI.sound inv fund test31730d16
private def path64498d16 : Tree := (.fork (.fork (.fork (.fork (.done [783,2093,2169,1138,752,271])
(.done [783,787,1269,586,646,1051]))
(.done [772,774,181,1807]))
(.fork (.done [772,1020,1291,1619,303,1807])
(.done [783,787,1269,586,271])))
(.fork (.fork (.done [2359,555,181,275,271])
(.done [772,2389,1620,753,303,1807]))
(.fork (.done [772,2319,645,43,271])
(.fork (.done [1920,1731,81,1371])
(.fork (.done [1920,1731,543,1807])
(.fork (.fork (.done [772,2324,1807])
(.done [772,2357,1807]))
(.done [772,2324,18,1807])))))))
private theorem test64498d16 : verify pool buyer (upper buyer) 64498 16 path64498d16=true := by decide +kernel
theorem proof64498d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 64498 (2^16) :=
  NativeUpperPathAPI.sound inv fund test64498d16
private def path2034d12 : Tree := (.fork (.fork (.done [960,539,474,271])
(.done [2359,2361,555,271]))
(.fork (.done [1783,974,1797,271])
(.done [783,787,568,1536,1766,2316,271])))
private theorem test2034d12 : verify pool buyer (upper buyer) 2034 12 path2034d12=true := by decide +kernel
theorem proof2034d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2034 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2034d12
private def path4082d13 : Tree := (.fork (.fork (.fork (.done [2216,271])
(.done [960,1083,2357,271]))
(.fork (.done [1783,1784,1623,271])
(.done [783,787,1091,1623,976,1807])))
(.fork (.fork (.fork (.fork (.done [1165,664,531,271])
(.done [783,787,2382,2318]))
(.done [1920,251,2381,976,271]))
(.fork (.done [1462,2382,2318])
(.done [783,787,1623,1549,1249])))
(.fork (.fork (.done [2359,931,882,2318])
(.done [862,402,1918,2318]))
(.fork (.done [783,787,801,1999,2318,271])
(.fork (.fork (.done [783,787,460,976,271])
(.done [783,787,460,271]))
(.done [783,787,2216,2319,81,1989,1039]))))))
private theorem test4082d13 : verify pool buyer (upper buyer) 4082 13 path4082d13=true := by decide +kernel
theorem proof4082d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4082 (2^13) :=
  NativeUpperPathAPI.sound inv fund test4082d13
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path8178d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [1616,1081,271])
(.done [2222,81,642,1371]))
(.fork (.done [960,1916,104,1986,271])
(.done [960,487,1371])))
(.done [783,787,1402,829,271]))
(.done [783,787,2382,2320,1180]))
(.done [783,787,2382,2318,271]))
(.fork (.fork (.done [2222,2318,271])
(.fork (.fork (.done [1783,2206,1365,976,271])
(.done [783,787,1402,271]))
(.done [783,787,2328,462,708,976,271])))
(.fork (.fork (.done [783,787,2216,976,271])
(.done [783,787,1550,976,1807]))
(.fork (.fork (.done [783,787,1550,976,271])
(.done [960,1083,2318,271]))
(.done [1783,366,645,43,271])))))
private theorem test8178d13 : verify pool buyer (upper buyer) 8178 13 path8178d13=true := by decide +kernel
theorem proof8178d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8178 (2^13) :=
  NativeUpperPathAPI.sound inv fund test8178d13
private def path10d8 : Tree := (.fork (.fork (.fork (.done [783,787,1459,468,1360,2368,642,1039])
(.done [864,1978,460,506,996,81,1398]))
(.fork (.done [969,1757,1949,1617,2216,81,1398])
(.fork (.done [864,1091,1502,1092,1948,974,539,474,81,1398])
(.done [960,2356,1364,2207,2368,642,1039]))))
(.fork (.fork (.fork (.fork (.done [783,787,1949,1617,2216])
(.done [783,787,2368,80]))
(.done [783,787,974,1984]))
(.fork (.done [969,1757,974,739,1039])
(.fork (.fork (.fork (.done [783,787,2368,642,274,1802,1986,1039])
(.fork (.done [1949,1716,1039])
(.done [482,593,801,709])))
(.done [960,1916,2356,1706,96,669,2270,240,180,80]))
(.done [783,787,974,1984]))))
(.done [1442,29,320,1125,2368,642,1039])))
private theorem test10d8 : verify pool buyer (upper buyer) 10 8 path10d8=true := by decide +kernel
theorem proof10d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10 (2^8) :=
  NativeUpperPathAPI.sound inv fund test10d8
private def path138d10 : Tree := (.fork (.fork (.fork (.done [1442,367,1041,1804,271])
(.fork (.done [2078,2368,642,258,1398])
(.done [1442,367,2368,642,1991,1039])))
(.fork (.fork (.fork (.done [864,1241,1243,2368,1398])
(.done [960,1080,81,1039]))
(.fork (.fork (.done [960,744,409,669,1986,1039])
(.done [960,1080,258,271]))
(.fork (.done [1920,1654,643,1398])
(.done [960,1080,1188,1050,1991,1039]))))
(.fork (.done [960,1080,1986,1039])
(.fork (.done [960,1080,258,271])
(.done [783,787,1620,901,81,1039])))))
(.fork (.fork (.fork (.done [783,787,882,1039])
(.done [960,1347,1939,137,1039]))
(.done [783,787,1617,1948,1041,1804,1392,1803,1806,1039]))
(.done [960,1347,555,1707,81,258,271])))
private theorem test138d10 : verify pool buyer (upper buyer) 138 10 path138d10=true := by decide +kernel
theorem proof138d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 138 (2^10) :=
  NativeUpperPathAPI.sound inv fund test138d10
private def path650d10 : Tree := (.done [783,787,1979,1039])
private theorem test650d10 : verify pool buyer (upper buyer) 650 10 path650d10=true := by decide +kernel
theorem proof650d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 650 (2^10) :=
  NativeUpperPathAPI.sound inv fund test650d10
private def path394d9 : Tree := (.done [783,787,1617,1948,2368,642,1039])
private theorem test394d9 : verify pool buyer (upper buyer) 394 9 path394d9=true := by decide +kernel
theorem proof394d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 394 (2^9) :=
  NativeUpperPathAPI.sound inv fund test394d9
private def path74d11 : Tree := (.fork (.done [2368,1369,1398])
(.fork (.fork (.fork (.done [1949,1230,539,474,1039])
(.done [1949,1272,1866,566,384,1039]))
(.done [2382,2380,384,1039]))
(.fork (.done [1949,801,709,1350,217,384,1039])
(.fork (.done [366,1986,384,1039])
(.fork (.done [2359,1703,1036,1708,2271,2319,384,1039])
(.done [1041,1803,1288,384,1039]))))))
private theorem test74d11 : verify pool buyer (upper buyer) 74 11 path74d11=true := by decide +kernel
theorem proof74d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 74 (2^11) :=
  NativeUpperPathAPI.sound inv fund test74d11
private def path1098d11 : Tree := (.fork (.fork (.done [2368,1369,1398])
(.fork (.done [2206,1365,1289,99])
(.done [2206,1365,1987,99])))
(.fork (.fork (.done [1296,765,695,830,828,2318,271])
(.fork (.fork (.done [2368,1369,1398])
(.done [1949,1617,1230,539,474]))
(.done [664])))
(.fork (.done [1949,1617,1623,1289,275,1991,99])
(.done [2368,1369,1398]))))
private theorem test1098d11 : verify pool buyer (upper buyer) 1098 11 path1098d11=true := by decide +kernel
theorem proof1098d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1098 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1098d11
private def path586d10 : Tree := (.fork (.done [1442,320,1125,2368,1369,1398])
(.fork (.done [783,787,1706,1034,409,2038,121,2151,1986,384,1039])
(.fork (.fork (.fork (.fork (.done [1604,1912,2095,1110,2319,2320,1039])
(.done [664,55,1655]))
(.fork (.done [960,1799,1130,2320,271])
(.done [783,787,543])))
(.done [783,787,2257,1110]))
(.fork (.fork (.done [783,787,2257,1110,2040,1371])
(.fork (.done [783,787,2318])
(.done [783,787,2318,274,1288])))
(.fork (.done [783,787,2257,1110,274,1288])
(.done [783,787,2257,1110]))))))
private theorem test586d10 : verify pool buyer (upper buyer) 586 10 path586d10=true := by decide +kernel
theorem proof586d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 586 (2^10) :=
  NativeUpperPathAPI.sound inv fund test586d10
private def path330d9 : Tree := (.fork (.done [783,787,1978,1948,2368,1369,1398])
(.fork (.fork (.done [664,384,1039])
(.fork (.done [1949,724,837,81,642,1655,384,1039])
(.fork (.done [664,1289])
(.done [2206,1365,1039]))))
(.done [1768,2329,1948,2368,1039])))
private theorem test330d9 : verify pool buyer (upper buyer) 330 9 path330d9=true := by decide +kernel
theorem proof330d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 330 (2^9) :=
  NativeUpperPathAPI.sound inv fund test330d9
private def path202d13 : Tree := (.fork (.fork (.fork (.done [1604,1257,2368,271])
(.done [1442,453,81,258,271]))
(.fork (.done [1442,453,932,789])
(.done [1442,453,81,264,271])))
(.fork (.done [1442,453,932,789])
(.done [1604,1257,2368,271])))
private theorem test202d13 : verify pool buyer (upper buyer) 202 13 path202d13=true := by decide +kernel
theorem proof202d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 202 (2^13) :=
  NativeUpperPathAPI.sound inv fund test202d13
private def path4298d17 : Tree := (.fork (.done [960,27,739,2321,1987,271])
(.done [2126,2246,1706,1986,1806,1289,558,827]))
private theorem test4298d17 : verify pool buyer (upper buyer) 4298 17 path4298d17=true := by decide +kernel
theorem proof4298d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4298 (2^17) :=
  NativeUpperPathAPI.sound inv fund test4298d17
private def path69834d17 : Tree := (.fork (.fork (.fork (.done [450,81,1986,1806,1289,275,825,70,99])
(.done [450,81,1986,1806,1289,99]))
(.done [450,81,271]))
(.fork (.fork (.done [450,81,271])
(.fork (.fork (.fork (.done [450,81,559,275,55,271])
(.fork (.fork (.done [450,81,1986])
(.done [450,81]))
(.fork (.done [450,81,1986,1854,1049])
(.fork (.done [450,2382,2321,42,271])
(.done [450,145,2321,1990,271])))))
(.fork (.done [450,81])
(.done [450,81,1986])))
(.fork (.done [450,81])
(.done [450,81,1986]))))
(.done [664,531,976,1289,99])))
private theorem test69834d17 : verify pool buyer (upper buyer) 69834 17 path69834d17=true := by decide +kernel
theorem proof69834d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 69834 (2^17) :=
  NativeUpperPathAPI.sound inv fund test69834d17
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path37066d16 : Tree := (.done [960,2321,98,645,827])
private theorem test37066d16 : verify pool buyer (upper buyer) 37066 16 path37066d16=true := by decide +kernel
theorem proof37066d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 37066 (2^16) :=
  NativeUpperPathAPI.sound inv fund test37066d16
private def path20682d15 : Tree := (.done [1604,1257,2206,1917,1083,271])
private theorem test20682d15 : verify pool buyer (upper buyer) 20682 15 path20682d15=true := by decide +kernel
theorem proof20682d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20682 (2^15) :=
  NativeUpperPathAPI.sound inv fund test20682d15
private def path12490d14 : Tree := (.done [1604,1257,2368,271])
private theorem test12490d14 : verify pool buyer (upper buyer) 12490 14 path12490d14=true := by decide +kernel
theorem proof12490d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12490 (2^14) :=
  NativeUpperPathAPI.sound inv fund test12490d14
private def path2250d12 : Tree := (.fork (.fork (.done [960,739,1807,384,1039])
(.fork (.done [1949,81,258,1986,384,1039])
(.done [1949,81,258,271])))
(.fork (.done [1949,81,258,1986,384,1039])
(.done [1949,81,258,271])))
private theorem test2250d12 : verify pool buyer (upper buyer) 2250 12 path2250d12=true := by decide +kernel
theorem proof2250d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2250 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2250d12
private def path1226d12 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [2222,1080,1986,384,271])
(.done [1041,1986,384,271]))
(.done [1949,1748,2163,829,384,271]))
(.done [1949,1748,2163,976,384,271]))
(.fork (.fork (.fork (.done [960,1083,1802,1986,384,271])
(.done [450,1595,1949,1269,303,1807,384,271]))
(.done [450,1595,1949,1748,2163,900,1715,384,271]))
(.done [1604,1257,1949,1269,303,1807])))
(.fork (.done [450,1595,1949,1748,2163,976,384,271])
(.fork (.fork (.done [1949,81,1986,384,271])
(.done [1428,1385,81,1039]))
(.fork (.fork (.done [960,1083,738,384,271])
(.done [1944,531,976,1807]))
(.done [960,1083,1081,997,384,271])))))
private theorem test1226d12 : verify pool buyer (upper buyer) 1226 12 path1226d12=true := by decide +kernel
theorem proof1226d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1226 (2^12) :=
  NativeUpperPathAPI.sound inv fund test1226d12
private def path3274d13 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [960,2319,98,271])
(.fork (.done [2368,1039])
(.done [960,271])))
(.fork (.done [960,271])
(.done [664,1807,99,271])))
(.done [1124,453,932,300,384,271]))
(.fork (.done [1949,1269,384,271])
(.done [2206,1917,1083,1373,55,271])))
(.done [1949,1617,1272,932,2321,384,271]))
private theorem test3274d13 : verify pool buyer (upper buyer) 3274 13 path3274d13=true := by decide +kernel
theorem proof3274d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3274 (2^13) :=
  NativeUpperPathAPI.sound inv fund test3274d13
private def path7370d13 : Tree := (.fork (.fork (.fork (.done [1341,1949,1748,2163,976,384,271])
(.done [1341,1949,81,1398]))
(.done [1341,1041,271]))
(.fork (.fork (.done [450,1595,1041,271])
(.done [450,1595,2368,1369,264,271]))
(.fork (.fork (.done [450,1595,2368,1369,264,271])
(.done [450,1595,1041,271]))
(.done [1238,1091,932,2321,384,271]))))
private theorem test7370d13 : verify pool buyer (upper buyer) 7370 13 path7370d13=true := by decide +kernel
theorem proof7370d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7370 (2^13) :=
  NativeUpperPathAPI.sound inv fund test7370d13
private def path714d12 : Tree := (.fork (.done [1604,1257,2206,1365,829,1289,275,644,99,384,271])
(.fork (.done [2222,905,439,1625,81,271])
(.fork (.done [960,1083,1365,2374])
(.done [1937,864,801,900,384,271]))))
private theorem test714d12 : verify pool buyer (upper buyer) 714 12 path714d12=true := by decide +kernel
theorem proof714d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 714 (2^12) :=
  NativeUpperPathAPI.sound inv fund test714d12
private def path2762d16 : Tree := (.done [2126,877,81,1039])
private theorem test2762d16 : verify pool buyer (upper buyer) 2762 16 path2762d16=true := by decide +kernel
theorem proof2762d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2762 (2^16) :=
  NativeUpperPathAPI.sound inv fund test2762d16
private def path35530d17 : Tree := (.fork (.done [1442,453,274,1019])
(.done [1604,1257,1949,801,1999,2178,2374]))
private theorem test35530d17 : verify pool buyer (upper buyer) 35530 17 path35530d17=true := by decide +kernel
theorem proof35530d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 35530 (2^17) :=
  NativeUpperPathAPI.sound inv fund test35530d17
private def path101066d18 : Tree := (.fork (.fork (.done [2359,1130,937])
(.fork (.fork (.fork (.fork (.fork (.done [2359,384])
(.done [1464,2368,1371]))
(.done [960,486,271]))
(.fork (.done [2359,384])
(.done [1442,453,645,1373,271])))
(.fork (.done [2359,302,751])
(.fork (.done [783,883,1716])
(.fork (.done [2222,1652,2372,643,1989,271])
(.done [2222,645,1039])))))
(.done [2359])))
(.done [1920,1563,281,2374]))
private theorem test101066d18 : verify pool buyer (upper buyer) 101066 18 path101066d18=true := by decide +kernel
theorem proof101066d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 101066 (2^18) :=
  NativeUpperPathAPI.sound inv fund test101066d18
private def path232138d19 : Tree := (.fork (.done [1442,453,1110,1807,1019])
(.fork (.fork (.fork (.fork (.done [2359,99,2377])
(.done [2359,645,1019]))
(.done [2126,596,2216,937]))
(.fork (.done [960,1796,302])
(.fork (.done [2359,1110,274])
(.done [772,2042,2216,937]))))
(.done [2141,145,413,2374])))
private theorem test232138d19 : verify pool buyer (upper buyer) 232138 19 path232138d19=true := by decide +kernel
theorem proof232138d19 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 232138 (2^19) :=
  NativeUpperPathAPI.sound inv fund test232138d19
private def path494282d21 : Tree := (.fork (.done [512,932,271])
(.fork (.fork (.fork (.done [2141,2368,271])
(.fork (.fork (.done [1442,2319,884,1371])
(.done [772,708,1138]))
(.fork (.fork (.done [772,1111,1185,433,1371])
(.done [772,1138]))
(.fork (.done [1442,2319,884,1371])
(.done [1442,2319,2152,476,789])))))
(.fork (.done [633,2354,645])
(.fork (.done [2126,2368,271])
(.fork (.fork (.fork (.done [1442,900])
(.done [1442,1807,48,187,57]))
(.done [633,1620]))
(.fork (.done [664,504])
(.done [682,1188,561,187,57]))))))
(.done [1442,453,2040,1371])))
private theorem test494282d21 : verify pool buyer (upper buyer) 494282 21 path494282d21=true := by decide +kernel
theorem proof494282d21 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 494282 (2^21) :=
  NativeUpperPathAPI.sound inv fund test494282d21
private def path1542858d21 : Tree := (.done [1442,453,274,1019])
private theorem test1542858d21 : verify pool buyer (upper buyer) 1542858 21 path1542858d21=true := by decide +kernel
theorem proof1542858d21 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1542858 (2^21) :=
  NativeUpperPathAPI.sound inv fund test1542858d21
private def path1018570d20 : Tree := (.done [2222,2178,2374])
private theorem test1018570d20 : verify pool buyer (upper buyer) 1018570 20 path1018570d20=true := by decide +kernel
theorem proof1018570d20 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1018570 (2^20) :=
  NativeUpperPathAPI.sound inv fund test1018570d20
private def path19146d15 : Tree := (.done [1428,1385,1188,1019])
private theorem test19146d15 : verify pool buyer (upper buyer) 19146 15 path19146d15=true := by decide +kernel
theorem proof19146d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 19146 (2^15) :=
  NativeUpperPathAPI.sound inv fund test19146d15
private def path10954d15 : Tree := (.done [1604,1257,1949,81,1039])
private theorem test10954d15 : verify pool buyer (upper buyer) 10954 15 path10954d15=true := by decide +kernel
theorem proof10954d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10954 (2^15) :=
  NativeUpperPathAPI.sound inv fund test10954d15
private def path27338d16 : Tree := (.done [1604,1257,1949,81,55,1039])
private theorem test27338d16 : verify pool buyer (upper buyer) 27338 16 path27338d16=true := by decide +kernel
theorem proof27338d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 27338 (2^16) :=
  NativeUpperPathAPI.sound inv fund test27338d16
private def path60106d17 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [894,306,2368,827])
(.done [783,385,1990,827]))
(.done [783,385,274]))
(.fork (.done [894,306,2368,1039])
(.done [1604,1257,2368,54,1039])))
(.fork (.done [1442,1807])
(.done [1604,1257,2368,1986,1990,1039])))
(.fork (.done [2126,1526,81,385,1990,1039])
(.done [1164,606,2216,1987,1039])))
(.done [783,1745,81,385,1397,271]))
private theorem test60106d17 : verify pool buyer (upper buyer) 60106 17 path60106d17=true := by decide +kernel
theorem proof60106d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 60106 (2^17) :=
  NativeUpperPathAPI.sound inv fund test60106d17
private def path125642d17 : Tree := (.fork (.fork (.done [783,1807,558,827])
(.done [2126,81,385,1397,271]))
(.fork (.fork (.done [783,385,274,558,502,827])
(.done [1604,1257,1041,1394,1039]))
(.fork (.done [2126,81,1397,271])
(.fork (.done [783,1230,1039])
(.done [2078,81,1990,1039])))))
private theorem test125642d17 : verify pool buyer (upper buyer) 125642 17 path125642d17=true := by decide +kernel
theorem proof125642d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 125642 (2^17) :=
  NativeUpperPathAPI.sound inv fund test125642d17
end CollatzConjecture.Profile31SecondForest

namespace CollatzConjecture.Profile31SecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31SecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path6858d14 : Tree := (.done [1604,1257,2206,1365,1289,275,99,384,1039])
private theorem test6858d14 : verify pool buyer (upper buyer) 6858 14 path6858d14=true := by decide +kernel
theorem proof6858d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6858 (2^14) :=
  NativeUpperPathAPI.sound inv fund test6858d14
private def path15050d16 : Tree := (.fork (.done [1604,1257,1949,1188,1019])
(.done [1604,1257,2368,1039]))
private theorem test15050d16 : verify pool buyer (upper buyer) 15050 16 path15050d16=true := by decide +kernel
theorem proof15050d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15050 (2^16) :=
  NativeUpperPathAPI.sound inv fund test15050d16
private def path47818d17 : Tree := (.fork (.done [1604,1257,1949,1188,1019])
(.fork (.done [1604,1257,2368,1039])
(.fork (.fork (.done [2204,1011,1807,2158,1398])
(.fork (.done [783,458,1539,1652,271])
(.done [2136,1782,932,271])))
(.fork (.done [2126,988,932,271])
(.done [2222,830,24,57])))))
private theorem test47818d17 : verify pool buyer (upper buyer) 47818 17 path47818d17=true := by decide +kernel
theorem proof47818d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 47818 (2^17) :=
  NativeUpperPathAPI.sound inv fund test47818d17
private def path113354d17 : Tree := (.fork (.fork (.fork (.fork (.done [960,1014,1807,424])
(.fork (.fork (.done [1101,81,2320,1039])
(.fork (.fork (.done [772,1115,274,558,21,43,57])
(.done [664,2321,218,271]))
(.fork (.fork (.fork (.done [1442,1245,271])
(.done [2141,2382,1654,271]))
(.done [633,1387,1289,558,21,43,57]))
(.done [170,2374,1050,1039]))))
(.done [1101,1188,1019])))
(.done [960,1014,338,827]))
(.done [2078,987,1706,2158,265,271]))
(.done [2136,1595,2368,1039]))
private theorem test113354d17 : verify pool buyer (upper buyer) 113354 17 path113354d17=true := by decide +kernel
theorem proof113354d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 113354 (2^17) :=
  NativeUpperPathAPI.sound inv fund test113354d17
private def path31434d16 : Tree := (.fork (.fork (.done [2126,1637,1706,180,668,271])
(.done [1920,144,2368,271]))
(.fork (.done [1442,453,2216,937,1990,1039])
(.done [2126,1706,2040,271])))
private theorem test31434d16 : verify pool buyer (upper buyer) 31434 16 path31434d16=true := by decide +kernel
theorem proof31434d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 31434 (2^16) :=
  NativeUpperPathAPI.sound inv fund test31434d16
private def path64202d17 : Tree := (.fork (.fork (.fork (.fork (.done [664,1657,77,1039])
(.fork (.done [664,645,1039])
(.done [1238,447,2368,1039])))
(.done [664,884,271]))
(.done [664,1990]))
(.fork (.fork (.done [960,1916,1039])
(.done [960,1083,385,1990,1039]))
(.done [960,1083,385,645,1039])))
private theorem test64202d17 : verify pool buyer (upper buyer) 64202 17 path64202d17=true := by decide +kernel
theorem proof64202d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 64202 (2^17) :=
  NativeUpperPathAPI.sound inv fund test64202d17
private def path129738d17 : Tree := (.fork (.fork (.fork (.fork (.done [664,2040,271])
(.done [664,2040,643,1398]))
(.fork (.fork (.done [664,2040,271])
(.fork (.done [450,379,2368,1039])
(.done [664,936,530])))
(.done [664,2377])))
(.fork (.done [960,1083,385,2040,271])
(.done [1604,1257,2368,1039])))
(.done [960,1083,385,1990]))
private theorem test129738d17 : verify pool buyer (upper buyer) 129738 17 path129738d17=true := by decide +kernel
theorem proof129738d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 129738 (2^17) :=
  NativeUpperPathAPI.sound inv fund test129738d17
private def path1738d11 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1428,2339,801,709,838,384,271])
(.done [1594,1415,2216,976,1807,1050,332,99]))
(.done [1604,853,1415,2216,829,1289,275,1039]))
(.fork (.done [960,1231,2216,384,271])
(.done [969,1757,1091,384,271])))
(.fork (.done [918,942,1706,669,181,1039])
(.done [2222,2044,2329,1272,81,265,1398])))
(.fork (.done [2126,1978,724,1351,1706,2039,744,409,1039])
(.fork (.done [2126,1091,1365,829,1807,275,1039])
(.fork (.fork (.fork (.fork (.done [2126,460,384,271])
(.done [2126,1976,384,271]))
(.done [2368,80,2169,648,384,271]))
(.done [1442,1365,543,384,271]))
(.fork (.done [960,1130,976,1039])
(.fork (.done [1442,1039])
(.done [2382,649,2168,81,258,271])))))))
private theorem test1738d11 : verify pool buyer (upper buyer) 1738 11 path1738d11=true := by decide +kernel
theorem proof1738d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1738 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1738d11
private def path458d13 : Tree := (.fork (.fork (.done [1604,1257,974,1763,99])
(.fork (.fork (.done [664])
(.fork (.done [1920,1410,429,648,1289,275,1991])
(.fork (.done [1920,1410,429,648])
(.done [1442,453]))))
(.fork (.done [864,1954,2216,2318,1289,1039])
(.fork (.fork (.fork (.done [2198,1041,2159,1991])
(.fork (.done [1954,801])
(.done [1776,2020,1269,644])))
(.fork (.done [1604,1364,1289,644])
(.done [1776,2020,1706,644])))
(.done [664])))))
(.fork (.done [2222,1866,128,2178,2374,99])
(.fork (.done [1604,1257,974,1763,99])
(.fork (.done [1920,1870,2329,1748,2163,1400])
(.done [1920,2217,1748,2163,1807,644])))))
private theorem test458d13 : verify pool buyer (upper buyer) 458 13 path458d13=true := by decide +kernel
theorem proof458d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 458 (2^13) :=
  NativeUpperPathAPI.sound inv fund test458d13
private def path4554d13 : Tree := (.done [1604,1257,1949,801,1999,2178,830,828,976,1289,99])
private theorem test4554d13 : verify pool buyer (upper buyer) 4554 13 path4554d13=true := by decide +kernel
theorem proof4554d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4554 (2^13) :=
  NativeUpperPathAPI.sound inv fund test4554d13
private def path2506d12 : Tree := (.done [664,1807,1050,99])
private theorem test2506d12 : verify pool buyer (upper buyer) 2506 12 path2506d12=true := by decide +kernel
theorem proof2506d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2506 (2^12) :=
  NativeUpperPathAPI.sound inv fund test2506d12
private def path1482d11 : Tree := (.fork (.fork (.done [664,1289,99])
(.fork (.done [2359,1130,1866,2374,267,1289])
(.done [1604,1257,1949,724,2374])))
(.fork (.done [2222,413,1866,2374])
(.fork (.fork (.fork (.fork (.done [1238,1041,385])
(.done [960,1799]))
(.done [1920,1273,532,921,830]))
(.fork (.done [1238,1954,81,258,271])
(.done [664,1289,275,1397,271])))
(.fork (.done [1238,2206,1365,81,258,271])
(.fork (.done [960,1799,1080,1039])
(.fork (.fork (.done [1442,555,1987,2040,1371])
(.fork (.done [1238,1949,1054])
(.done [1442,555,1987,1806,1289,275,1991])))
(.done [1238,1041,259,264,2159,1397,271])))))))
private theorem test1482d11 : verify pool buyer (upper buyer) 1482 11 path1482d11=true := by decide +kernel
theorem proof1482d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1482 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1482d11
private def path970d10 : Tree := (.fork (.fork (.fork (.done [1604,1257,1041,385,1987,271])
(.done [1604,1257,1041,385,98,645,1039]))
(.done [1604,1257,1041,385,98,1990,1039]))
(.fork (.fork (.done [1604,1257,2206,1039])
(.done [1604,1257,1041,385,1039]))
(.done [1604,1257,1041,385,98,1990,1372,1039])))
private theorem test970d10 : verify pool buyer (upper buyer) 970 10 path970d10=true := by decide +kernel
theorem proof970d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 970 (2^10) :=
  NativeUpperPathAPI.sound inv fund test970d10
private def path42d10 : Tree := (.fork (.fork (.fork (.done [1124,367,1949,460,997])
(.done [960,1763,669,2319,1039]))
(.fork (.fork (.done [1780,1449,1617,2324,692])
(.done [1780,1449,1617,724,1271,81,258,2040,1371]))
(.fork (.done [960,1763,669,2319,1039])
(.done [1124,1850,1800,872,81,1371]))))
(.fork (.fork (.done [1124])
(.done [783,787,1850,1800,872]))
(.fork (.fork (.done [960,1916,1365])
(.done [783,787,774,2220,2218]))
(.fork (.done [1124,1745,1617,801])
(.done [783,1466,1949,1748,112,2101])))))
private theorem test42d10 : verify pool buyer (upper buyer) 42 10 path42d10=true := by decide +kernel
theorem proof42d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 42 (2^10) :=
  NativeUpperPathAPI.sound inv fund test42d10
end CollatzConjecture.Profile31SecondForest
