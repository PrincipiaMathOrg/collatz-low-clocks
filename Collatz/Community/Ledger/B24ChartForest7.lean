import Collatz.Community.Ledger.B24ChartForms
import Collatz.Community.Ledger.Row314BinaryJoin

/-! B24 cover, forest chunk 7: each subtree is checked by `NativeUpperPathAPI.verify` (kernel
computation) and turned into a `Row314BinaryJoin.Result` by `NativeUpperPathAPI.sound`. -/
namespace CollatzConjecture.B24ChartForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open B24ChartForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path9d6 : Tree := (.fork (.done [773,489,683,533,318,295,396,765,714,727,738,931,711])
(.fork (.fork (.done [773,396,291,716,380,727,738,711])
(.done [773,422,767,1022,1010,633,711]))
(.fork (.done [870,58,683,533,318,295,1065,624])
(.done [870,58,683,22,1065]))))
private theorem test9d6 : verify pool buyer (upper buyer) 9 6 path9d6=true := by decide +kernel
theorem proof9d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^6) :=
  NativeUpperPathAPI.sound inv fund test9d6
private def path41d6 : Tree := (.fork (.fork (.done [354,416,1142,1139,682,254,275,533,585,577,571,476,23,382,706,1058,610])
(.done [623,647,382,706,1058,610]))
(.fork (.done [870,58,254,275,24,49,633,863,709,934,931,711])
(.done [870,246,526,805,798,801,995,957,396,765,934,931,711])))
private theorem test41d6 : verify pool buyer (upper buyer) 41 6 path41d6=true := by decide +kernel
theorem proof41d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 41 (2^6) :=
  NativeUpperPathAPI.sound inv fund test41d6
private def path25d6 : Tree := (.fork (.fork (.done [954,992,944,986,1145,1147,22,291,624])
(.fork (.done [58,352,704,488,422])
(.done [529,334,347,75,824,147])))
(.done [58,683,533,318,295,396,765,624]))
private theorem test25d6 : verify pool buyer (upper buyer) 25 6 path25d6=true := by decide +kernel
theorem proof25d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^6) :=
  NativeUpperPathAPI.sound inv fund test25d6
private def path57d6 : Tree := (.fork (.fork (.done [870,68,812,809,1116,1113,1111,633,499,711])
(.done [773,422]))
(.fork (.done [870,246,526,814,995,957,476])
(.fork (.done [623,477])
(.done [526,314,995,957]))))
private theorem test57d6 : verify pool buyer (upper buyer) 57 6 path57d6=true := by decide +kernel
theorem proof57d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 57 (2^6) :=
  NativeUpperPathAPI.sound inv fund test57d6
private def path5d6 : Tree := (.done [870,246,574,580,533,585,577,571,476,23,824,147])
private theorem test5d6 : verify pool buyer (upper buyer) 5 6 path5d6=true := by decide +kernel
theorem proof5d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^6) :=
  NativeUpperPathAPI.sound inv fund test5d6
private def path37d6 : Tree := (.fork (.done [870,533,585,577,571,476,23,824,147])
(.fork (.fork (.fork (.done [870,354,416,1140,1143,794,423,550,661])
(.done [133,75,488,550,661]))
(.done [151,879,488,422,1010,794]))
(.done [133,296,824,147])))
private theorem test37d6 : verify pool buyer (upper buyer) 37 6 path37d6=true := by decide +kernel
theorem proof37d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 37 (2^6) :=
  NativeUpperPathAPI.sound inv fund test37d6
private def path21d6 : Tree := (.fork (.done [533,1084,1027,476,23,824,147,550,787,610])
(.fork (.done [533,49,781,152,863,709,498,169])
(.done [870,58,824,147,550,661,610])))
private theorem test21d6 : verify pool buyer (upper buyer) 21 6 path21d6=true := by decide +kernel
theorem proof21d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21 (2^6) :=
  NativeUpperPathAPI.sound inv fund test21d6
private def path53d6 : Tree := (.fork (.done [533,49,477,550,661,610])
(.done [533,49,23,824,147,498,169]))
private theorem test53d6 : verify pool buyer (upper buyer) 53 6 path53d6=true := by decide +kernel
theorem proof53d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 53 (2^6) :=
  NativeUpperPathAPI.sound inv fund test53d6
private def path13d6 : Tree := (.fork (.fork (.fork (.done [533,585,577,571,162,491,934,469,686,711])
(.fork (.done [748,386,910,934,610])
(.done [870,58,48,532,666,162,653,635,711])))
(.fork (.done [870,554,552,75,410,413,533,49,398,502,709,934,610])
(.done [952,991,29,407,415,533,313,307,802,884])))
(.fork (.done [520,266,253,1033,666,897,910,934,931,711])
(.fork (.done [623,861,281,1128,628,210,182,887,387,118,620,610])
(.done [623,861,281,1128,210,182,200,706,1058,934,610]))))
private theorem test13d6 : verify pool buyer (upper buyer) 13 6 path13d6=true := by decide +kernel
theorem proof13d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^6) :=
  NativeUpperPathAPI.sound inv fund test13d6
private def path45d6 : Tree := (.fork (.done [533,585,577,571,158,1097,502,709,934,610])
(.fork (.fork (.done [870,58,683,533,585,577,571,398,291,640,659,610])
(.fork (.fork (.done [1130,533,963,884,628,964,982,610])
(.fork (.done [870,132,682,398,765,146,711])
(.done [870,132,682,398,765,498,169,220,216,212,877,444,602])))
(.fork (.done [870,1160,242,474,57,668,932,940,711])
(.done [623,861,281,668,625,146,711]))))
(.fork (.done [870,574,580,372,846,43,897,910,934,931,711])
(.done [870,260,33,372,846,43,897,910,934,931,711]))))
private theorem test45d6 : verify pool buyer (upper buyer) 45 6 path45d6=true := by decide +kernel
theorem proof45d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 45 (2^6) :=
  NativeUpperPathAPI.sound inv fund test45d6
end CollatzConjecture.B24ChartForest
