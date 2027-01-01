import Collatz.Community.Ledger.B24ChartForms
import Collatz.Community.Ledger.Row314BinaryJoin

/-! B24 cover, forest chunk 8: each subtree is checked by `NativeUpperPathAPI.verify` (kernel
computation) and turned into a `Row314BinaryJoin.Result` by `NativeUpperPathAPI.sound`. -/
namespace CollatzConjecture.B24ChartForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open B24ChartForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path29d6 : Tree := (.fork (.fork (.fork (.fork (.done [970,998,667,884,457])
(.done [870,533,1084,1027,1098,143,795,884,457]))
(.fork (.fork (.fork (.done [773,489,1128,628,964,610])
(.done [870,960,565,24,49,470,610]))
(.fork (.done [74,247,958,895,905,484,636])
(.done [870,58,704,794,636])))
(.fork (.fork (.fork (.fork (.done [617,422])
(.done [870,24,49,862]))
(.fork (.done [773,422,828,821])
(.fork (.fork (.done [617,422,146,487])
(.done [617,422,146,120,487]))
(.fork (.done [773,422])
(.done [1151,769,470])))))
(.fork (.done [1151,769,22,935])
(.done [870,968,996])))
(.fork (.fork (.fork (.done [74,296,22,621,711])
(.fork (.done [74,296,270,1035,964,610])
(.done [74,296,470,610])))
(.fork (.done [74,296,470,610])
(.done [74,296,22,422,164,113,610])))
(.fork (.fork (.done [773,422,494,383,20,676])
(.done [773,422,164,113,602]))
(.done [773,489,473,677]))))))
(.fork (.fork (.done [317,509,158,924,862,194,189,211,964,610])
(.done [773,667,398,709,146,610]))
(.fork (.fork (.fork (.done [151,730,477,895,905,681])
(.fork (.done [773,667,794])
(.done [773,667,598,764,397,902,211,964,610])))
(.fork (.done [623,647,662,146,610])
(.done [72,968,996,152,41,293,1035,964,610])))
(.done [773,667,884,457]))))
(.fork (.fork (.fork (.fork (.done [773,667,794])
(.done [773,667,488,422,146]))
(.done [773,667,488,422,146,602]))
(.fork (.done [361,247,86,85,388,146])
(.done [361,247,86,85,794])))
(.done [361,247,197,193,525,533,49,23,470,706,1058,708,503,399,884,457])))
private theorem test29d6 : verify pool buyer (upper buyer) 29 6 path29d6=true := by decide +kernel
theorem proof29d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29 (2^6) :=
  NativeUpperPathAPI.sound inv fund test29d6
private def path61d6 : Tree := (.done [533,585,577,571,476,23,633,863,765,934,610])
private theorem test61d6 : verify pool buyer (upper buyer) 61 6 path61d6=true := by decide +kernel
theorem proof61d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 61 (2^6) :=
  NativeUpperPathAPI.sound inv fund test61d6
private def path3d6 : Tree := (.fork (.done [74,296,263,356,585,577,571,476])
(.done [240,870,58,274,834,533,585,577,571,476]))
private theorem test3d6 : verify pool buyer (upper buyer) 3 6 path3d6=true := by decide +kernel
theorem proof3d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^6) :=
  NativeUpperPathAPI.sound inv fund test3d6
private def path35d6 : Tree := (.fork (.done [74,350,337,328,1145,1147,533,477,400,639,933,625])
(.done [74,296,866,872,276,477,400,639,448,701]))
private theorem test35d6 : verify pool buyer (upper buyer) 35 6 path35d6=true := by decide +kernel
theorem proof35d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 35 (2^6) :=
  NativeUpperPathAPI.sound inv fund test35d6
private def path19d6 : Tree := (.fork (.fork (.done [240,533,23,382,1058])
(.done [240,58,488,422,795,533,23,382,1058]))
(.done [240,228,218,126,533,23,897,693,910]))
private theorem test19d6 : verify pool buyer (upper buyer) 19 6 path19d6=true := by decide +kernel
theorem proof19d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 19 (2^6) :=
  NativeUpperPathAPI.sound inv fund test19d6
private def path51d6 : Tree := (.done [74,350,337,328,1145,1147,24,49,477,756,898,295,291])
private theorem test51d6 : verify pool buyer (upper buyer) 51 6 path51d6=true := by decide +kernel
theorem proof51d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 51 (2^6) :=
  NativeUpperPathAPI.sound inv fund test51d6
private def path11d5 : Tree := (.done [240,870,58,24,49,477])
private theorem test11d5 : verify pool buyer (upper buyer) 11 5 path11d5=true := by decide +kernel
theorem proof11d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^5) :=
  NativeUpperPathAPI.sound inv fund test11d5
private def path27d5 : Tree := (.done [623,861,281,533,585,577,571])
private theorem test27d5 : verify pool buyer (upper buyer) 27 5 path27d5=true := by decide +kernel
theorem proof27d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 27 (2^5) :=
  NativeUpperPathAPI.sound inv fund test27d5
private def path7d6 : Tree := (.fork (.fork (.fork (.done [1011,1023,766])
(.done [74,296,1013,1041,473]))
(.done [474,57,1011,1023,766]))
(.done [74,296,1013,1041,488,915,767,1022,1010,533,585,577,571,476,745,632,897,693,910]))
private theorem test7d6 : verify pool buyer (upper buyer) 7 6 path7d6=true := by decide +kernel
theorem proof7d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^6) :=
  NativeUpperPathAPI.sound inv fund test7d6
private def path39d6 : Tree := (.fork (.done [240,675,76,24,325,341,1027])
(.fork (.done [240,675,76,330,245,14,48,981,702,1027])
(.done [74,296,477])))
private theorem test39d6 : verify pool buyer (upper buyer) 39 6 path39d6=true := by decide +kernel
theorem proof39d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 39 (2^6) :=
  NativeUpperPathAPI.sound inv fund test39d6
end CollatzConjecture.B24ChartForest
