import Collatz.Community.Ledger.NativeLowerClockBookForms
namespace CollatzConjecture.NativeLowerClockBookForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeLowerClockBookForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path79d7 : Tree := (.fork (.fork (.fork (.done [687,415,708,1291])
(.done [1771,122,1769,90]))
(.done [634,1022,1336,99,1213]))
(.fork (.fork (.done [640,1574])
(.fork (.done [687,415,129,1642,1693,315])
(.done [634,1022,1336,1213])))
(.done [1160,784,1062,1438,1291])))
private theorem test79d7 : verify pool buyer (upper buyer) 79 7 path79d7=true := by decide +kernel
theorem proof79d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 79 (2^7) :=
  NativeUpperPathAPI.sound inv fund test79d7
private def path47d6 : Tree := (.fork (.fork (.done [687,1134,922,1336,1213])
(.fork (.done [687,415,1614,1731])
(.fork (.done [1672,310,364,1482,558,480,147,1538,447])
(.done [687,415,1663]))))
(.fork (.fork (.done [687,1134,922,99,1213])
(.done [687,1134,922,1336,99,1213]))
(.fork (.fork (.done [687,1134,922,99,1213])
(.done [687,1134,922,1336,99,1213]))
(.fork (.done [687,1769,90])
(.fork (.done [933,922,99,1213])
(.done [1490,1706,1466]))))))
private theorem test47d6 : verify pool buyer (upper buyer) 47 6 path47d6=true := by decide +kernel
theorem proof47d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 47 (2^6) :=
  NativeUpperPathAPI.sound inv fund test47d6
private def path31d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [1451,1491,712,1624])
(.done [956,119,91,1768]))
(.done [687,1134,932]))
(.fork (.fork (.done [1312,1465,1600,1022,432,1213])
(.done [687,1134,932]))
(.done [687,1134,922,1213])))
(.fork (.fork (.done [661,1221,1483,526,1098])
(.done []))
(.done [687,1134,1621,1321])))
(.fork (.fork (.done [687,415,129,1439,785])
(.fork (.fork (.done [1483,248,763,1078,643,401])
(.done [1215,473,1473]))
(.done [687,1134,932,1774,1379])))
(.fork (.fork (.done [634,1607,1473])
(.done [687,415,129,1439,785]))
(.done [687,415,1345,1439,785]))))
private theorem test31d6 : verify pool buyer (upper buyer) 31 6 path31d6=true := by decide +kernel
theorem proof31d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 31 (2^6) :=
  NativeUpperPathAPI.sound inv fund test31d6
private def path63d6 : Tree := (.fork (.fork (.fork (.done [687,1134,932,1160])
(.done [541,945,1463]))
(.fork (.done [712,1624,1672,1614,1067])
(.done [634,1607])))
(.fork (.done [634,1607])
(.done [687,415,129,1439,1063,785])))
private theorem test63d6 : verify pool buyer (upper buyer) 63 6 path63d6=true := by decide +kernel
theorem proof63d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 63 (2^6) :=
  NativeUpperPathAPI.sound inv fund test63d6
end CollatzConjecture.NativeLowerClockBookForest
