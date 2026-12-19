import Collatz.Community.Ledger.B24ChartForms
import Collatz.Community.Ledger.Row314BinaryJoin

/-! B24 cover, forest chunk 9: each subtree is checked by `NativeUpperPathAPI.verify` (kernel
computation) and turned into a `Row314BinaryJoin.Result` by `NativeUpperPathAPI.sound`. -/
namespace CollatzConjecture.B24ChartForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open B24ChartForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path23d6 : Tree := (.fork (.fork (.fork (.fork (.done [240,526,805,5,8,31,37,386,715])
(.done [74,296,1013,1041,533,239,702,1027]))
(.fork (.fork (.fork (.done [623,599,1128,168,477])
(.done [623,599,1128,168,715]))
(.fork (.done [74,247,158,898,715,934,610])
(.done [839,1128,168,610])))
(.fork (.done [623,599,533,134,477])
(.done [623,599,968,996,47,715]))))
(.fork (.done [74,296,1013,1041,22,282,257,477])
(.done [74,296,1013,1041,897,693,910])))
(.fork (.done [48,258,285,25,533,239,702,1027])
(.done [74,296,1013,1041,533,239,702,1027,476,396,291])))
private theorem test23d6 : verify pool buyer (upper buyer) 23 6 path23d6=true := by decide +kernel
theorem proof23d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 23 (2^6) :=
  NativeUpperPathAPI.sound inv fund test23d6
private def path55d6 : Tree := (.fork (.done [74,296,1013,1041,533,239,702,1027,476,933,625])
(.done [48,25,533,239,702,1027]))
private theorem test55d6 : verify pool buyer (upper buyer) 55 6 path55d6=true := by decide +kernel
theorem proof55d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 55 (2^6) :=
  NativeUpperPathAPI.sound inv fund test55d6
private def path15d6 : Tree := (.fork (.fork (.fork (.done [74,346,335,682,254,533,585,577,571])
(.done [240,870,958,1013,1041,533,585,577,571]))
(.fork (.done [240,870,1086,1072,682,533,477])
(.fork (.done [74,296,585,577,571])
(.done [74,296,533,585,577,571]))))
(.fork (.fork (.done [240,870,675,835,275,533,585,577,571])
(.fork (.done [426,170,173,532,24,1027])
(.done [34,556,222,733,893,533,291,477])))
(.done [240,870,958,1013,1041,1128,168,689,632,934,469,610])))
private theorem test15d6 : verify pool buyer (upper buyer) 15 6 path15d6=true := by decide +kernel
theorem proof15d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15 (2^6) :=
  NativeUpperPathAPI.sound inv fund test15d6
private def path47d6 : Tree := (.fork (.fork (.done [74,296,533,585,577,571])
(.done [74,296,104,367,585,577,571]))
(.fork (.done [74,296,48,585,577,571])
(.done [74,296,48,288,310,302,533,585,577,571])))
private theorem test47d6 : verify pool buyer (upper buyer) 47 6 path47d6=true := by decide +kernel
theorem proof47d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 47 (2^6) :=
  NativeUpperPathAPI.sound inv fund test47d6
private def path31d6 : Tree := (.fork (.fork (.done [240,870,58,968,996,898,295,291])
(.fork (.done [240,870,1086,1072,245,497,1033,532,598])
(.fork (.done [74,296,452,147,935])
(.done [240,6,1086,1072,331,598]))))
(.fork (.fork (.done [240,870,58,274,834,48,318,295,291])
(.done [240,870,58,533,387,462,402,765]))
(.fork (.done [215,225,100,127,1033,532,668,625])
(.done [240,870,958,1018,1006,872,276,44,736,533]))))
private theorem test31d6 : verify pool buyer (upper buyer) 31 6 path31d6=true := by decide +kernel
theorem proof31d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 31 (2^6) :=
  NativeUpperPathAPI.sound inv fund test31d6
private def path63d6 : Tree := (.fork (.fork (.done [240,870,58,533,585,577,571,625])
(.done [240,870,58,533,386,744,625]))
(.fork (.done [240,870,58,274,834,533,585,577,571,118,620,935])
(.done [496,244,331,1138,1143,668,625])))
private theorem test63d6 : verify pool buyer (upper buyer) 63 6 path63d6=true := by decide +kernel
theorem proof63d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 63 (2^6) :=
  NativeUpperPathAPI.sound inv fund test63d6
end CollatzConjecture.B24ChartForest
