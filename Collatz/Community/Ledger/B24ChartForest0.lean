import Collatz.Community.Ledger.B24ChartForms
import Collatz.Community.Ledger.Row314BinaryJoin

/-! B24 cover, forest chunk 0: each subtree is checked by `NativeUpperPathAPI.verify` (kernel
computation) and turned into a `Row314BinaryJoin.Result` by `NativeUpperPathAPI.sound`. -/
namespace CollatzConjecture.B24ChartForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open B24ChartForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d6 : Tree := (.fork (.fork (.done [56,475,184,175,488,422,938,610])
(.fork (.done [488,22,282,257,91,95])
(.done [623,287,481,422,624,168])))
(.fork (.fork (.fork (.fork (.done [488,422,895,908])
(.done [1128,628,964,982,829]))
(.done [488,440,690,886,183,211,220,216,212,1133]))
(.done [488,386,385,938,610]))
(.fork (.fork (.fork (.fork (.fork (.done [748,895,908,789])
(.fork (.done [748,938,935,854])
(.done [56,475,1128,628,432,854])))
(.fork (.done [748,290,66])
(.done [748,764,933])))
(.fork (.done [748,624,168])
(.done [748,624,168,933])))
(.done [970,873,488,938,610]))
(.fork (.fork (.done [748,476,382,147])
(.fork (.done [970,116,1093,938,610])
(.fork (.done [56,475,668,154,484])
(.done [748,356,968,996]))))
(.done [656,725,356,363,369,696,273,485,155])))))
private theorem test0d6 : verify pool buyer (upper buyer) 0 6 path0d6=true := by decide +kernel
theorem proof0d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^6) :=
  NativeUpperPathAPI.sound inv fund test0d6
private def path32d6 : Tree := (.fork (.fork (.fork (.done [581,575,75,488,422,938,610])
(.fork (.done [656,356,178,207,625,938,610])
(.done [671,141,343,244,822,625,938,395])))
(.done [870,86,1104,470,706,1058,938,610]))
(.done [777]))
private theorem test32d6 : verify pool buyer (upper buyer) 32 6 path32d6=true := by decide +kernel
theorem proof32d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 32 (2^6) :=
  NativeUpperPathAPI.sound inv fund test32d6
private def path16d6 : Tree := (.fork (.fork (.done [870,526,814,176,205,374,45,118,620,610])
(.fork (.done [58,834,1128,964,982,829,938,610])
(.done [151,879,488,422,938,610])))
(.done [870,58,274,834,488,476,624,938,610]))
private theorem test16d6 : verify pool buyer (upper buyer) 16 6 path16d6=true := by decide +kernel
theorem proof16d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16 (2^6) :=
  NativeUpperPathAPI.sound inv fund test16d6
end CollatzConjecture.B24ChartForest
