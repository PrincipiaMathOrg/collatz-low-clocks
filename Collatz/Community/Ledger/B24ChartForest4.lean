import Collatz.Community.Ledger.B24ChartForms
import Collatz.Community.Ledger.Row314BinaryJoin

/-! B24 cover, forest chunk 4: each subtree is checked by `NativeUpperPathAPI.verify` (kernel
computation) and turned into a `Row314BinaryJoin.Result` by `NativeUpperPathAPI.sound`. -/
namespace CollatzConjecture.B24ChartForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open B24ChartForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path24d6 : Tree := (.done [623,287,481,422,767,1022,1010,897,910,550,661,938,610])
private theorem test24d6 : verify pool buyer (upper buyer) 24 6 path24d6=true := by decide +kernel
theorem proof24d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 24 (2^6) :=
  NativeUpperPathAPI.sound inv fund test24d6
private def path56d6 : Tree := (.fork (.fork (.done [488,422,767,1022,1010,386,385,982,1091,829,938,610])
(.done [488,422,767,1022,1010,386,385,938,610]))
(.fork (.fork (.done [870,737,288,104,697,1032,273,1065,1132,602])
(.done [488,422,767,1022,1010,897,910,938,610]))
(.fork (.fork (.done [870,737,288,1033,505,147,113,1159,934,610])
(.done [522,474,57,386,385,965,220,216,938,610]))
(.fork (.done [870,58,274,834,386,727,738,938,610])
(.done [870,529,27,386,385,938,610])))))
private theorem test56d6 : verify pool buyer (upper buyer) 56 6 path56d6=true := by decide +kernel
theorem proof56d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 56 (2^6) :=
  NativeUpperPathAPI.sound inv fund test56d6
private def path4d6 : Tree := (.done [240,1075,721,995,957,938,610])
private theorem test4d6 : verify pool buyer (upper buyer) 4 6 path4d6=true := by decide +kernel
theorem proof4d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^6) :=
  NativeUpperPathAPI.sound inv fund test4d6
private def path36d6 : Tree := (.done [240,870,58,488,422,1065])
private theorem test36d6 : verify pool buyer (upper buyer) 36 6 path36d6=true := by decide +kernel
theorem proof36d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 36 (2^6) :=
  NativeUpperPathAPI.sound inv fund test36d6
private def path20d6 : Tree := (.done [240,1075,721,913,374,45,712,933,938,610])
private theorem test20d6 : verify pool buyer (upper buyer) 20 6 path20d6=true := by decide +kernel
theorem proof20d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^6) :=
  NativeUpperPathAPI.sound inv fund test20d6
private def path52d6 : Tree := (.done [240,870,58,409,274,968,996,282,257,434,437,1048,1050,91,95,938,610])
private theorem test52d6 : verify pool buyer (upper buyer) 52 6 path52d6=true := by decide +kernel
theorem proof52d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 52 (2^6) :=
  NativeUpperPathAPI.sound inv fund test52d6
private def path12d6 : Tree := (.fork (.fork (.fork (.done [74,58,488,422,770])
(.done [74,58,897,910,828,821]))
(.fork (.done [240,870,58,488,476,939,1065])
(.fork (.done [74,360,268,382,483,618,711])
(.done [240,870,58,488,476,895,908]))))
(.fork (.done [240,870,58,897,910,939,828,821])
(.fork (.fork (.fork (.done [100,178,207,782,1132,602])
(.fork (.fork (.fork (.done [126,777,445,1132,602])
(.fork (.done [74,950,153,711])
(.done [74,966,291,935,711])))
(.done [100,178,207,929,478,711]))
(.done [100,382,483,492,211,628,964,1132,602])))
(.fork (.fork (.fork (.done [245,949,1011,770,1132,602])
(.done [74,58,178,207,782,1132,602]))
(.fork (.fork (.done [74,6,42,1011,770])
(.done [74,3,42,1011,770,1132,602]))
(.done [476,832,711])))
(.fork (.done [245,476,832,711])
(.done [126,178,207,782,1132,602]))))
(.fork (.fork (.done [970,230,667,1011,770,1132,602])
(.done [74,247,58,533,291,939,770]))
(.fork (.done [126,897,910,935,1127,601,711])
(.fork (.done [100,488,422,770])
(.done [100,533,152,939,770,1132,602])))))))
private theorem test12d6 : verify pool buyer (upper buyer) 12 6 path12d6=true := by decide +kernel
theorem proof12d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^6) :=
  NativeUpperPathAPI.sound inv fund test12d6
private def path44d6 : Tree := (.fork (.fork (.done [240,870,58,897,910,938,935,610])
(.done [240,870,58,382,744,882,211,628,964,610]))
(.fork (.fork (.fork (.fork (.done [74,58,1128,629])
(.done [74,58,488,22,624,628,964,610]))
(.fork (.fork (.done [74,58,1128,964,610])
(.done [970,998,116,22,935,610]))
(.done [74,58,897,910,624,220,216,212,877,1132,602])))
(.fork (.done [74,58,488,915,938,935,610])
(.done [74,58,488,915,828,821])))
(.fork (.done [74,58,488,22,295,727,738,938,935,610])
(.done [74,58,897,910,624,628,964,610]))))
private theorem test44d6 : verify pool buyer (upper buyer) 44 6 path44d6=true := by decide +kernel
theorem proof44d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 44 (2^6) :=
  NativeUpperPathAPI.sound inv fund test44d6
end CollatzConjecture.B24ChartForest
