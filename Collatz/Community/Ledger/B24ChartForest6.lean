import Collatz.Community.Ledger.B24ChartForms
import Collatz.Community.Ledger.Row314BinaryJoin

/-! B24 cover, forest chunk 6: each subtree is checked by `NativeUpperPathAPI.verify` (kernel
computation) and turned into a `Row314BinaryJoin.Result` by `NativeUpperPathAPI.sound`. -/
namespace CollatzConjecture.B24ChartForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open B24ChartForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path50d6 : Tree := (.fork (.done [240,1032,252,267,39,532,477,452,147])
(.fork (.fork (.done [240,101,488,915])
(.fork (.done [74,574,580,842,845,43,477,936,610])
(.done [970,998,116,716])))
(.fork (.fork (.fork (.fork (.fork (.fork (.done [240,43,477,452,147])
(.done [1151]))
(.fork (.done [970,998,291])
(.done [240,668,630,868,610])))
(.done [240,773,716,291,610]))
(.done [74,675,76,488,915]))
(.done [240,773,936,821]))
(.done [240,870,58,477,712,147]))))
private theorem test50d6 : verify pool buyer (upper buyer) 50 6 path50d6=true := by decide +kernel
theorem proof50d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 50 (2^6) :=
  NativeUpperPathAPI.sound inv fund test50d6
private def path10d6 : Tree := (.done [870,58,488,422])
private theorem test10d6 : verify pool buyer (upper buyer) 10 6 path10d6=true := by decide +kernel
theorem proof10d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10 (2^6) :=
  NativeUpperPathAPI.sound inv fund test10d6
private def path42d6 : Tree := (.fork (.fork (.done [870,1116,1118,1123,320,512,567,897,910,764])
(.fork (.done [773,117,477,712,764])
(.fork (.fork (.done [748,1008,477,712,764])
(.done [1156,1076,44,1024]))
(.fork (.done [773,1093,1046,742,856])
(.done [870,58,488,422,476])))))
(.fork (.fork (.done [870,1114,1121,1125,1142,1139,43,477])
(.done [558,578,287]))
(.fork (.done [870,58,454,501,650,1046,742,856,477])
(.done [126,43,533,129,477]))))
private theorem test42d6 : verify pool buyer (upper buyer) 42 6 path42d6=true := by decide +kernel
theorem proof42d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 42 (2^6) :=
  NativeUpperPathAPI.sound inv fund test42d6
private def path26d6 : Tree := (.fork (.fork (.done [870,58,488,476,938,936,610])
(.done [870,137,1005,1031,668]))
(.fork (.done [870,58,488,422])
(.done [870,58,1007,1019,938])))
private theorem test26d6 : verify pool buyer (upper buyer) 26 6 path26d6=true := by decide +kernel
theorem proof26d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 26 (2^6) :=
  NativeUpperPathAPI.sound inv fund test26d6
private def path58d6 : Tree := (.fork (.done [870,58,488,422])
(.fork (.done [870,1052,359,531,526,314,900,889,938,936,610])
(.fork (.done [870,58,867,1013,1041,477])
(.done [773,1093,1046,476,294]))))
private theorem test58d6 : verify pool buyer (upper buyer) 58 6 path58d6=true := by decide +kernel
theorem proof58d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 58 (2^6) :=
  NativeUpperPathAPI.sound inv fund test58d6
private def path6d6 : Tree := (.fork (.fork (.done [870,950,946,988,81,83,477,386,385,610])
(.done [870,247,1075,721,9,995,957,824,404,147,938,610]))
(.done [870,1088,1060,1001,975,1063,174,185,520,252,267,39,532,382,744,483,765,708,159,938,610]))
private theorem test6d6 : verify pool buyer (upper buyer) 6 6 path6d6=true := by decide +kernel
theorem proof6d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^6) :=
  NativeUpperPathAPI.sound inv fund test6d6
private def path38d6 : Tree := (.fork (.done [870,58,274,834,1075,721,36,30,235,995,957,938,610])
(.done [870,58,867,1013,1041,477,938,610]))
private theorem test38d6 : verify pool buyer (upper buyer) 38 6 path38d6=true := by decide +kernel
theorem proof38d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 38 (2^6) :=
  NativeUpperPathAPI.sound inv fund test38d6
private def path22d6 : Tree := (.done [74,58,867,1013,1041,470,910,550,661,938,610])
private theorem test22d6 : verify pool buyer (upper buyer) 22 6 path22d6=true := by decide +kernel
theorem proof22d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22 (2^6) :=
  NativeUpperPathAPI.sound inv fund test22d6
private def path54d6 : Tree := (.fork (.done [240,520,252,267,39,532,470,910,550,661,938,610])
(.done [240,1075,721,36,30,235,995,957,476,470,910,550,661,938,610]))
private theorem test54d6 : verify pool buyer (upper buyer) 54 6 path54d6=true := by decide +kernel
theorem proof54d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 54 (2^6) :=
  NativeUpperPathAPI.sound inv fund test54d6
private def path14d6 : Tree := (.fork (.fork (.fork (.done [240,520,1033,477,386,482,159,938,610])
(.done [240,520,1033,477,22,159,938,610]))
(.fork (.done [970,998,231,116,489,872,276,938,610])
(.done [240,1075,721,288,938,610])))
(.fork (.done [240,520,1033,477,570,576,584,532,470,910,934,610])
(.done [74,574,580,477,824,752,147,938,610])))
private theorem test14d6 : verify pool buyer (upper buyer) 14 6 path14d6=true := by decide +kernel
theorem proof14d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^6) :=
  NativeUpperPathAPI.sound inv fund test14d6
private def path46d6 : Tree := (.fork (.done [870,58,274,834,477,570,576,584,532,382,744,295,938,610])
(.done [870,58,274,834,250,906,234,31,37,735,273,1065]))
private theorem test46d6 : verify pool buyer (upper buyer) 46 6 path46d6=true := by decide +kernel
theorem proof46d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 46 (2^6) :=
  NativeUpperPathAPI.sound inv fund test46d6
private def path30d5 : Tree := (.done [240,870,58,867,1013,1041,477,938,610])
private theorem test30d5 : verify pool buyer (upper buyer) 30 5 path30d5=true := by decide +kernel
theorem proof30d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30 (2^5) :=
  NativeUpperPathAPI.sound inv fund test30d5
private def path1d6 : Tree := (.done [870,1003,1015,1029,526,814,995,957,476,23,382,706,1058,624])
private theorem test1d6 : verify pool buyer (upper buyer) 1 6 path1d6=true := by decide +kernel
theorem proof1d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^6) :=
  NativeUpperPathAPI.sound inv fund test1d6
private def path33d6 : Tree := (.done [870,1003,1015,1029,75,533,585,577,571,476,23,382,706,1058,624])
private theorem test33d6 : verify pool buyer (upper buyer) 33 6 path33d6=true := by decide +kernel
theorem proof33d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 33 (2^6) :=
  NativeUpperPathAPI.sound inv fund test33d6
private def path17d6 : Tree := (.done [870,354,416,1142,1139,533,318,295])
private theorem test17d6 : verify pool buyer (upper buyer) 17 6 path17d6=true := by decide +kernel
theorem proof17d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^6) :=
  NativeUpperPathAPI.sound inv fund test17d6
private def path49d6 : Tree := (.done [870,246,350,337,328,1145,1147,533,585,577,571])
private theorem test49d6 : verify pool buyer (upper buyer) 49 6 path49d6=true := by decide +kernel
theorem proof49d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 49 (2^6) :=
  NativeUpperPathAPI.sound inv fund test49d6
end CollatzConjecture.B24ChartForest
