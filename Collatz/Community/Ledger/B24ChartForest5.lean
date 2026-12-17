import Collatz.Community.Ledger.B24ChartForms
import Collatz.Community.Ledger.Row314BinaryJoin

/-! B24 cover, forest chunk 5: each subtree is checked by `NativeUpperPathAPI.verify` (kernel
computation) and turned into a `Row314BinaryJoin.Result` by `NativeUpperPathAPI.sound`. -/
namespace CollatzConjecture.B24ChartForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open B24ChartForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path28d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [240,1075,721,374,45,476,828,821])
(.done [74,950,237,422,932,774,625,478,821]))
(.fork (.fork (.fork (.done [240,773,667,884])
(.done [240,1156,932,711]))
(.done [74,247,24,1027,828,821]))
(.done [74,247,462,765,478,610])))
(.fork (.done [826,275,422,932,774,625,602])
(.done [561,517,497,244,462,765,478,610])))
(.fork (.fork (.fork (.done [240,178,207,775,610])
(.done [240,968,996,938,610]))
(.fork (.done [240,773,828,926,610])
(.done [240,178,207,782])))
(.fork (.fork (.done [240,178,207])
(.fork (.fork (.done [240,533,796,273])
(.done [240,24,1080,1066,806]))
(.fork (.done [240,773,722,1078,610])
(.done [240,897,910,938,610]))))
(.done [240,178,207,782]))))
(.fork (.fork (.fork (.fork (.fork (.fork (.done [561,517,1128,964,982,610])
(.done [561,517,668]))
(.fork (.fork (.fork (.done [245,668])
(.done [298,910]))
(.fork (.done [298,910,478,982,610])
(.fork (.done [24,942,156])
(.done [24,49,931,711]))))
(.fork (.done [561,517,668])
(.done [240,298,910]))))
(.done [240,773,667,884]))
(.done [561,517,1128,629,625,478,469,880,711]))
(.fork (.done [240,773,667,884])
(.fork (.fork (.done [670,897,910,764])
(.done [970,116,667,794]))
(.fork (.done [670,357,422,895,908])
(.fork (.done [240,897,910,935,711])
(.fork (.done [240,533,932,610])
(.done [240,897,910,610])))))))
(.fork (.fork (.done [240,178,207,628,964,982,610])
(.fork (.done [240,671,100,668])
(.done [240,897,910])))
(.fork (.done [240,870,58,668])
(.done [840,345,670,24,1027,476])))))
private theorem test28d6 : verify pool buyer (upper buyer) 28 6 path28d6=true := by decide +kernel
theorem proof28d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28 (2^6) :=
  NativeUpperPathAPI.sound inv fund test28d6
private def path60d6 : Tree := (.fork (.fork (.done [240,897,910])
(.fork (.fork (.fork (.done [488,422,767,792])
(.done [240,777,1064,938]))
(.fork (.done [240,462,765,828,965,629])
(.fork (.done [240,777])
(.done [240,773,422,767,792]))))
(.fork (.fork (.fork (.fork (.done [240,777,1064])
(.done [240,270,339]))
(.done [240,1156]))
(.fork (.done [240,533])
(.done [488,915,676])))
(.done [970,667,1011,1023,792]))))
(.fork (.fork (.done [240,773,386,385])
(.done [74,58,1128,629]))
(.fork (.fork (.done [240,520,374,45,938,624,164,602])
(.fork (.fork (.done [64,897,910])
(.done [74,58,1128,629]))
(.fork (.fork (.done [74,58,1128,629])
(.done [64,533,291]))
(.fork (.fork (.done [74,58,1128,629])
(.done [64,382,1058]))
(.fork (.done [317,476,602])
(.done [64,897,693,194,211]))))))
(.fork (.done [74,58,1128,629])
(.done [240,530,897,910])))))
private theorem test60d6 : verify pool buyer (upper buyer) 60 6 path60d6=true := by decide +kernel
theorem proof60d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 60 (2^6) :=
  NativeUpperPathAPI.sound inv fund test60d6
private def path2d6 : Tree := (.fork (.done [240,960,978,995,957,938])
(.fork (.fork (.fork (.fork (.fork (.done [668])
(.done [777,486,829]))
(.done [43,382,147]))
(.done [477,938,895,908]))
(.done [477,938,935,610]))
(.fork (.done [100,668])
(.fork (.fork (.done [100,668,1010,382])
(.done [558,578,481,422]))
(.done [100,773,938,935,610])))))
private theorem test2d6 : verify pool buyer (upper buyer) 2 6 path2d6=true := by decide +kernel
theorem proof2d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^6) :=
  NativeUpperPathAPI.sound inv fund test2d6
private def path34d6 : Tree := (.fork (.done [240,773,452,147])
(.done [240,870,323,308,300,43,884]))
private theorem test34d6 : verify pool buyer (upper buyer) 34 6 path34d6=true := by decide +kernel
theorem proof34d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 34 (2^6) :=
  NativeUpperPathAPI.sound inv fund test34d6
private def path18d6 : Tree := (.fork (.done [240,870,1116,1118,1123,320,33,43,477,938])
(.done [74,350,337,328,1145,1147,1032,252,267,39,532,477,938]))
private theorem test18d6 : verify pool buyer (upper buyer) 18 6 path18d6=true := by decide +kernel
theorem proof18d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18 (2^6) :=
  NativeUpperPathAPI.sound inv fund test18d6
end CollatzConjecture.B24ChartForest
