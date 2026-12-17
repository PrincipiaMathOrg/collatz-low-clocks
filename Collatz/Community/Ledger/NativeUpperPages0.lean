import Collatz.Community.Ledger.NativeUpperForms
namespace CollatzConjecture.NativeUpperForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeUpperForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d3 : Tree := (.fork (.fork (.done [466,648,346,264])
(.fork (.done [466,648,853,208])
(.done [466,648,643,553,361])))
(.done [727,886,730,418,190,361,763,811]))
private theorem test0d3 : verify pool buyer (upper buyer) 0 3 path0d3=true := by decide +kernel
theorem proof0d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^3) :=
  NativeUpperPathAPI.sound inv fund test0d3
private def path4d7 : Tree := (.done [466,648,643,734,702,143,571,352,677])
private theorem test4d7 : verify pool buyer (upper buyer) 4 7 path4d7=true := by decide +kernel
theorem proof4d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^7) :=
  NativeUpperPathAPI.sound inv fund test4d7
private def path68d8 : Tree := (.fork (.fork (.fork (.fork (.done [551,734,352,188,101,677])
(.fork (.fork (.done [551,734,883])
(.done [551,644,786]))
(.fork (.fork (.done [551,644,786])
(.done [466,648,883]))
(.done [551,734,702,854,366,677]))))
(.fork (.done [522,644,786])
(.done [551,734,883])))
(.done [551,734,587,10,677]))
(.fork (.done [468,294,346,264,883])
(.fork (.done [466,648,816,754,369])
(.fork (.fork (.done [727,92,346,264])
(.done [727,92,734,690]))
(.fork (.done [466,790,778,619,10,677])
(.fork (.done [544,690])
(.done [727,346,264])))))))
private theorem test68d8 : verify pool buyer (upper buyer) 68 8 path68d8=true := by decide +kernel
theorem proof68d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 68 (2^8) :=
  NativeUpperPathAPI.sound inv fund test68d8
private def path196d8 : Tree := (.done [744,294,763,811])
private theorem test196d8 : verify pool buyer (upper buyer) 196 8 path196d8=true := by decide +kernel
theorem proof196d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 196 (2^8) :=
  NativeUpperPathAPI.sound inv fund test196d8
private def path36d9 : Tree := (.done [544,766,734,352,677])
private theorem test36d9 : verify pool buyer (upper buyer) 36 9 path36d9=true := by decide +kernel
theorem proof36d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 36 (2^9) :=
  NativeUpperPathAPI.sound inv fund test36d9
private def path292d10 : Tree := (.fork (.done [727,355,562,587,268])
(.fork (.done [744,41,702,106,369])
(.fork (.done [727,525,494,702,624,268])
(.fork (.done [466,857])
(.done [727,862,763,811])))))
private theorem test292d10 : verify pool buyer (upper buyer) 292 10 path292d10=true := by decide +kernel
theorem proof292d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 292 (2^10) :=
  NativeUpperPathAPI.sound inv fund test292d10
private def path804d11 : Tree := (.fork (.done [41,570,268])
(.fork (.fork (.fork (.done [711,786])
(.done [727,355,575,337]))
(.done [551,587,624,369]))
(.fork (.fork (.fork (.done [294,74])
(.done [41,673]))
(.fork (.fork (.done [551,673])
(.done [294,74]))
(.fork (.done [711,573,268])
(.fork (.fork (.done [451,575])
(.done [551,673]))
(.done [466,355,681])))))
(.done [711,575,337]))))
private theorem test804d11 : verify pool buyer (upper buyer) 804 11 path804d11=true := by decide +kernel
theorem proof804d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 804 (2^11) :=
  NativeUpperPathAPI.sound inv fund test804d11
private def path1828d11 : Tree := (.fork (.fork (.done [434,549,702,133,335])
(.fork (.fork (.fork (.fork (.done [466,648,346,264,883])
(.done [544,575,481,335]))
(.done [544,672,880,481,88,8,335]))
(.done [744,656,293,325,335]))
(.done [712,187,570,268])))
(.done [830,549,702,624,369]))
private theorem test1828d11 : verify pool buyer (upper buyer) 1828 11 path1828d11=true := by decide +kernel
theorem proof1828d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1828 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1828d11
private def path164d8 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [727,553,575])
(.done [727,747]))
(.done [466,790,352,677]))
(.fork (.fork (.fork (.done [727,686,352,677])
(.fork (.done [434,549,644,812])
(.done [522,346,264])))
(.done [434,553,740,431]))
(.fork (.done [434,352,677])
(.done [522,576,708]))))
(.done [466,790,346,264,560]))
(.fork (.done [466,790,734,352,677])
(.fork (.done [727,549])
(.done [727,553,575]))))
private theorem test164d8 : verify pool buyer (upper buyer) 164 8 path164d8=true := by decide +kernel
theorem proof164d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 164 (2^8) :=
  NativeUpperPathAPI.sound inv fund test164d8
private def path100d7 : Tree := (.done [544,288,766,763,811])
private theorem test100d7 : verify pool buyer (upper buyer) 100 7 path100d7=true := by decide +kernel
theorem proof100d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 100 (2^7) :=
  NativeUpperPathAPI.sound inv fund test100d7
private def path20d5 : Tree := (.fork (.done [466,648,643,553,763,811])
(.fork (.fork (.fork (.fork (.done [727,294,549])
(.done [727,553,763,678]))
(.done [727,553,763,678,48]))
(.done [727,642,346,264]))
(.done [743,416,294,346,264,883])))
private theorem test20d5 : verify pool buyer (upper buyer) 20 5 path20d5=true := by decide +kernel
theorem proof20d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^5) :=
  NativeUpperPathAPI.sound inv fund test20d5
private def path12d6 : Tree := (.fork (.fork (.fork (.done [544,286])
(.done [466,648,696]))
(.fork (.done [466,648,844,681,181])
(.fork (.done [466,648,749,256])
(.done [544,286]))))
(.fork (.fork (.done [466,648,749,241,811,15,366,189,677])
(.done [466,648,596,241,678,49]))
(.fork (.fork (.fork (.done [466,648,587,755])
(.done [466,790,763,678,49]))
(.done [466,648,587,623,268]))
(.fork (.done [727,217,553,763,678,49])
(.fork (.done [466,648,587,659])
(.done [727,492,681,181]))))))
private theorem test12d6 : verify pool buyer (upper buyer) 12 6 path12d6=true := by decide +kernel
theorem proof12d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^6) :=
  NativeUpperPathAPI.sound inv fund test12d6
private def path44d7 : Tree := (.fork (.fork (.fork (.done [544,286,740,431])
(.done [544,286,361,763,678,49,884]))
(.fork (.done [868,553,708])
(.fork (.fork (.fork (.done [544,644])
(.done [727,853]))
(.done [727,492]))
(.fork (.done [868,553])
(.done [727,853])))))
(.fork (.done [466,648,446,293,708])
(.done [466,648,764,536,859,587,659])))
private theorem test44d7 : verify pool buyer (upper buyer) 44 7 path44d7=true := by decide +kernel
theorem proof44d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 44 (2^7) :=
  NativeUpperPathAPI.sound inv fund test44d7
private def path108d7 : Tree := (.fork (.fork (.done [466,648,643,553,740,431])
(.fork (.fork (.fork (.done [727,542,377,391,353,854])
(.done [727,394]))
(.fork (.done [743,446,293,786,659])
(.done [743,844])))
(.done [466,302,553,644,325,571,352,677])))
(.done [544,286,361,702,143,571,623,268]))
private theorem test108d7 : verify pool buyer (upper buyer) 108 7 path108d7=true := by decide +kernel
theorem proof108d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 108 (2^7) :=
  NativeUpperPathAPI.sound inv fund test108d7
private def path28d5 : Tree := (.done [788,294,643,553,361,763,811])
private theorem test28d5 : verify pool buyer (upper buyer) 28 5 path28d5=true := by decide +kernel
theorem proof28d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28 (2^5) :=
  NativeUpperPathAPI.sound inv fund test28d5
private def path2d2 : Tree := (.fork (.fork (.done [466,788,643,553,346,811])
(.done [727,294,346,811]))
(.fork (.done [466,648,853,208,670,472,586])
(.done [291,518,439,361])))
private theorem test2d2 : verify pool buyer (upper buyer) 2 2 path2d2=true := by decide +kernel
theorem proof2d2 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^2) :=
  NativeUpperPathAPI.sound inv fund test2d2
end CollatzConjecture.NativeUpperForest

namespace CollatzConjecture.NativeUpperForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeUpperForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path1d4 : Tree := (.fork (.fork (.done [727,128,594,658,369])
(.fork (.done [727,518,439,754,268])
(.fork (.done [727,814,708])
(.done [457,582,669]))))
(.fork (.done [466,460,846,778,391,734,142,268])
(.done [466,460,846,824,598,142,268])))
private theorem test1d4 : verify pool buyer (upper buyer) 1 4 path1d4=true := by decide +kernel
theorem proof1d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^4) :=
  NativeUpperPathAPI.sound inv fund test1d4
private def path9d6 : Tree := (.fork (.done [727,814,347,361,658,107,624,369])
(.fork (.fork (.fork (.done [727,814,786,185])
(.fork (.done [790,596,855,758,624,369])
(.fork (.done [460,670,472,586])
(.done [790,346,811]))))
(.fork (.done [727,814,762,880,268])
(.done [460,594,241,811])))
(.fork (.done [790,361,880,268])
(.done [460,594,241,811]))))
private theorem test9d6 : verify pool buyer (upper buyer) 9 6 path9d6=true := by decide +kernel
theorem proof9d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^6) :=
  NativeUpperPathAPI.sound inv fund test9d6
private def path41d6 : Tree := (.fork (.fork (.done [204,670,472,586,142,268])
(.done [648,747,142,268]))
(.fork (.fork (.fork (.done [648,286,361,484,236,301,142,268])
(.fork (.done [648,658,369])
(.done [866,658,268])))
(.fork (.done [204,853,142,268])
(.done [204,670,472,734,142,268])))
(.fork (.done [727,670,472,734,142,268])
(.done [727,853,142,268]))))
private theorem test41d6 : verify pool buyer (upper buyer) 41 6 path41d6=true := by decide +kernel
theorem proof41d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 41 (2^6) :=
  NativeUpperPathAPI.sound inv fund test41d6
private def path25d5 : Tree := (.done [652,291,518,439,346,811,658,369])
private theorem test25d5 : verify pool buyer (upper buyer) 25 5 path25d5=true := by decide +kernel
theorem proof25d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^5) :=
  NativeUpperPathAPI.sound inv fund test25d5
private def path5d7 : Tree := (.fork (.done [744,439,594,735,268])
(.done [744,439,644,786]))
private theorem test5d7 : verify pool buyer (upper buyer) 5 7 path5d7=true := by decide +kernel
theorem proof5d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^7) :=
  NativeUpperPathAPI.sound inv fund test5d7
private def path69d12 : Tree := (.done [551,288,391,268])
private theorem test69d12 : verify pool buyer (upper buyer) 69 12 path69d12=true := by decide +kernel
theorem proof69d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 69 (2^12) :=
  NativeUpperPathAPI.sound inv fund test69d12
private def path2117d15 : Tree := (.done [466,790,735,625,268])
private theorem test2117d15 : verify pool buyer (upper buyer) 2117 15 path2117d15=true := by decide +kernel
theorem proof2117d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2117 (2^15) :=
  NativeUpperPathAPI.sound inv fund test2117d15
private def path18501d17 : Tree := (.fork (.done [727,355,325,569,571,335])
(.fork (.fork (.fork (.fork (.done [320,838])
(.done [551,879,32,335]))
(.done [727,355,602,153,125,677]))
(.done [457,876,101,677]))
(.fork (.done [727,355,602,153,125,677])
(.fork (.fork (.done [466,439,706])
(.fork (.done [727,355,174,335])
(.done [457,876,101,677])))
(.done [727,355,325,90,35,572,268])))))
private theorem test18501d17 : verify pool buyer (upper buyer) 18501 17 path18501d17=true := by decide +kernel
theorem proof18501d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18501 (2^17) :=
  NativeUpperPathAPI.sound inv fund test18501d17
private def path84037d17 : Tree := (.fork (.done [457,876,101,677])
(.fork (.fork (.fork (.done [466,850,688,529,335])
(.fork (.done [466,204,391])
(.fork (.done [466,348,391,897,268])
(.done [466,766,484,429,224,268]))))
(.done [727,814,484,429,224,308]))
(.done [466,850,688,569,571,335])))
private theorem test84037d17 : verify pool buyer (upper buyer) 84037 17 path84037d17=true := by decide +kernel
theorem proof84037d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 84037 (2^17) :=
  NativeUpperPathAPI.sound inv fund test84037d17
private def path51269d16 : Tree := (.fork (.done [727,374,154,335])
(.fork (.fork (.done [727,355,325,268])
(.done [727,355,855,268]))
(.fork (.fork (.done [466,648,720,335])
(.done [466,121,325,268]))
(.fork (.done [466,286,606,572,268])
(.done [466,648,858,515,110])))))
private theorem test51269d16 : verify pool buyer (upper buyer) 51269 16 path51269d16=true := by decide +kernel
theorem proof51269d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 51269 (2^16) :=
  NativeUpperPathAPI.sound inv fund test51269d16
private def path10309d14 : Tree := (.done [727,394,787,325,335])
private theorem test10309d14 : verify pool buyer (upper buyer) 10309 14 path10309d14=true := by decide +kernel
theorem proof10309d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10309 (2^14) :=
  NativeUpperPathAPI.sound inv fund test10309d14
private def path6213d13 : Tree := (.done [654,128,533,484,429,224,308])
private theorem test6213d13 : verify pool buyer (upper buyer) 6213 13 path6213d13=true := by decide +kernel
theorem proof6213d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6213 (2^13) :=
  NativeUpperPathAPI.sound inv fund test6213d13
private def path1093d11 : Tree := (.fork (.fork (.fork (.done [743,391,268])
(.fork (.done [466,790,690])
(.fork (.done [466,790,606,335])
(.fork (.done [466,846,754,143,341,688,335])
(.done [466,790,587,688,335])))))
(.fork (.done [466,790,690])
(.fork (.fork (.fork (.done [466,790,606,528,335])
(.done [727,391,625,369]))
(.fork (.fork (.done [727,391,308])
(.done [466,790,533,760,308]))
(.fork (.done [551,606,424,143,341,688,335])
(.done [551,606,528,335]))))
(.done [727,391,268]))))
(.fork (.done [466,846,855,224,308])
(.done [466,286,690])))
private theorem test1093d11 : verify pool buyer (upper buyer) 1093 11 path1093d11=true := by decide +kernel
theorem proof1093d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1093 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1093d11
private def path581d10 : Tree := (.fork (.fork (.fork (.done [466,790,873,880,757])
(.done [466,790,644,325,335]))
(.done [466,790,533,484,429,224,308]))
(.done [380,253,286,735,268]))
private theorem test581d10 : verify pool buyer (upper buyer) 581 10 path581d10=true := by decide +kernel
theorem proof581d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 581 (2^10) :=
  NativeUpperPathAPI.sound inv fund test581d10
private def path325d9 : Tree := (.done [466,846,806,30,557,786])
private theorem test325d9 : verify pool buyer (upper buyer) 325 9 path325d9=true := by decide +kernel
theorem proof325d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 325 (2^9) :=
  NativeUpperPathAPI.sound inv fund test325d9
private def path197d8 : Tree := (.fork (.done [99,286,735,268])
(.fork (.done [466,460,286,644,786])
(.fork (.fork (.done [286,644,325,335])
(.done [727,814,762,336,855,268]))
(.fork (.fork (.done [466,862,690,855,308])
(.done [466,862,644,325,335]))
(.fork (.fork (.done [286,644,325,335])
(.done [727,692,853,340,142,369]))
(.fork (.done [466,648,682,600,443,369])
(.done [743,644,15])))))))
private theorem test197d8 : verify pool buyer (upper buyer) 197 8 path197d8=true := by decide +kernel
theorem proof197d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 197 (2^8) :=
  NativeUpperPathAPI.sound inv fund test197d8
private def path37d9 : Tree := (.fork (.fork (.done [712,735,143,43,677])
(.fork (.fork (.done [712,644,786])
(.done [712,750,677]))
(.fork (.fork (.done [712,853,366,677])
(.done [712,644,786]))
(.fork (.fork (.done [712,644,786])
(.fork (.done [712,750,677])
(.done [743,829,366,677])))
(.done [712,853,658,757])))))
(.fork (.fork (.fork (.done [727,542,644,883])
(.fork (.done [204,599,570,335])
(.done [727,816,48,561])))
(.done [727,542,735,143,43,677]))
(.fork (.done [727,286,533,883])
(.fork (.done [648,533,763,811])
(.done [727,595,735])))))
private theorem test37d9 : verify pool buyer (upper buyer) 37 9 path37d9=true := by decide +kernel
theorem proof37d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 37 (2^9) :=
  NativeUpperPathAPI.sound inv fund test37d9
end CollatzConjecture.NativeUpperForest

namespace CollatzConjecture.NativeUpperForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeUpperForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path293d9 : Tree := (.fork (.fork (.fork (.fork (.done [466,525,690,268])
(.done [466,525,690]))
(.fork (.done [466,846,569,571,142,268])
(.fork (.fork (.done [466,363,15])
(.done [466,846,690,268]))
(.fork (.done [727,891,488,268])
(.done [466,846,366,364,42,142,268])))))
(.fork (.done [466,846,533,763,811])
(.done [466,846,690])))
(.fork (.done [466,846,533,763,811])
(.done [466,846,855])))
private theorem test293d9 : verify pool buyer (upper buyer) 293 9 path293d9=true := by decide +kernel
theorem proof293d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 293 (2^9) :=
  NativeUpperPathAPI.sound inv fund test293d9
private def path165d8 : Tree := (.fork (.done [727,394,690,483,369])
(.done [727,595,853,483,369]))
private theorem test165d8 : verify pool buyer (upper buyer) 165 8 path165d8=true := by decide +kernel
theorem proof165d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 165 (2^8) :=
  NativeUpperPathAPI.sound inv fund test165d8
private def path101d7 : Tree := (.fork (.fork (.fork (.done [727,286,533,763,811])
(.done [727,286,690]))
(.fork (.fork (.done [727,217,332,241,811])
(.done [727,286,690]))
(.fork (.done [727,217,735,43,677])
(.done [466,862,606,142,268]))))
(.fork (.done [744,439,594,332,241,811])
(.done [727,730,418,190,690])))
private theorem test101d7 : verify pool buyer (upper buyer) 101 7 path101d7=true := by decide +kernel
theorem proof101d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 101 (2^7) :=
  NativeUpperPathAPI.sound inv fund test101d7
private def path21d7 : Tree := (.done [466,518,128,330,800,477,385,15])
private theorem test21d7 : verify pool buyer (upper buyer) 21 7 path21d7=true := by decide +kernel
theorem proof21d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21 (2^7) :=
  NativeUpperPathAPI.sound inv fund test21d7
private def path85d8 : Tree := (.fork (.fork (.fork (.done [466,857,532,690])
(.done [466,857]))
(.fork (.done [727,814,164,15,224,308])
(.fork (.done [466,857,532,690])
(.done [466,857]))))
(.fork (.done [434,346,264])
(.fork (.fork (.done [747,734])
(.done [457,582]))
(.fork (.fork (.done [727,492,533,903])
(.done [727,492,48,344,903]))
(.done [727,492,658,757])))))
private theorem test85d8 : verify pool buyer (upper buyer) 85 8 path85d8=true := by decide +kernel
theorem proof85d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 85 (2^8) :=
  NativeUpperPathAPI.sound inv fund test85d8
private def path213d10 : Tree := (.fork (.done [796,644,786])
(.fork (.fork (.done [727,814,735,390,527,369])
(.done [727,814,880,268]))
(.fork (.fork (.done [727,814,281,20,25])
(.done [727,814,880,268]))
(.done [320,594,390,340,757]))))
private theorem test213d10 : verify pool buyer (upper buyer) 213 10 path213d10=true := by decide +kernel
theorem proof213d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 213 (2^10) :=
  NativeUpperPathAPI.sound inv fund test213d10
private def path725d11 : Tree := (.fork (.done [727,644,786])
(.fork (.done [727,814,855,369])
(.fork (.fork (.done [727,824,369])
(.done [727,644,786,369]))
(.fork (.done [727,853,835,811])
(.done [727,814,573,268])))))
private theorem test725d11 : verify pool buyer (upper buyer) 725 11 path725d11=true := by decide +kernel
theorem proof725d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 725 (2^11) :=
  NativeUpperPathAPI.sound inv fund test725d11
private def path1749d13 : Tree := (.fork (.done [727,853,757])
(.fork (.done [727,644,786])
(.fork (.fork (.done [466,857,569,369])
(.done [727,394,658,268]))
(.fork (.fork (.done [727,394,658,268])
(.fork (.done [466,857,484,236,282])
(.done [715,573,369])))
(.fork (.done [551,573,369])
(.fork (.done [551,883,111])
(.fork (.done [551,760,308])
(.done [727,644,325,335]))))))))
private theorem test1749d13 : verify pool buyer (upper buyer) 1749 13 path1749d13=true := by decide +kernel
theorem proof1749d13 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1749 (2^13) :=
  NativeUpperPathAPI.sound inv fund test1749d13
private def path5845d17 : Tree := (.fork (.done [716,880,18,757])
(.done [727,814,658,482,369]))
private theorem test5845d17 : verify pool buyer (upper buyer) 5845 17 path5845d17=true := by decide +kernel
theorem proof5845d17 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5845 (2^17) :=
  NativeUpperPathAPI.sound inv fund test5845d17
private def path71381d18 : Tree := (.fork (.fork (.done [727,814,880,18,369])
(.done [434,169,484,426,369]))
(.fork (.done [466,848,390])
(.fork (.done [727,814,880,18,369])
(.fork (.done [466,525,345])
(.fork (.done [466,525,233,369])
(.done [466,857,310]))))))
private theorem test71381d18 : verify pool buyer (upper buyer) 71381 18 path71381d18=true := by decide +kernel
theorem proof71381d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 71381 (2^18) :=
  NativeUpperPathAPI.sound inv fund test71381d18
private def path202453d18 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [434,390])
(.fork (.done [466,862,298,18,369])
(.fork (.done [694,779,841,369])
(.done [434,573,369]))))
(.done [434,390,428,308]))
(.fork (.done [466,396,298,18,369])
(.done [434,390])))
(.fork (.done [466,862,84,428,308])
(.done [727,330,618,308])))
(.done [727,814,880,18,369]))
private theorem test202453d18 : verify pool buyer (upper buyer) 202453 18 path202453d18=true := by decide +kernel
theorem proof202453d18 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 202453 (2^18) :=
  NativeUpperPathAPI.sound inv fund test202453d18
private def path38613d16 : Tree := (.fork (.done [466,210,658,482,369])
(.fork (.fork (.fork (.done [466,857,900])
(.fork (.done [207,166,148])
(.done [207,166,148,54,45,308])))
(.fork (.done [866,166,148])
(.fork (.done [727,692,337,307,369])
(.fork (.done [727,606,89,268])
(.done [727,644,233,268])))))
(.fork (.fork (.fork (.fork (.done [727,814,345])
(.done [727,492,84,105,757]))
(.done [866,760,308]))
(.fork (.done [727,814,880,18,369])
(.fork (.done [727,644,61,369])
(.done [866,760,308]))))
(.done [727,594,166,148]))))
private theorem test38613d16 : verify pool buyer (upper buyer) 38613 16 path38613d16=true := by decide +kernel
theorem proof38613d16 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 38613 (2^16) :=
  NativeUpperPathAPI.sound inv fund test38613d16
private def path22229d15 : Tree := (.fork (.fork (.done [727,814,690,233,590,268])
(.done [727,814,690,61,369]))
(.fork (.fork (.fork (.done [466,396,758,233,369])
(.fork (.done [727,814,690,224,308])
(.done [727,814,690,224,369])))
(.fork (.done [727,814,690,233,590,268])
(.fork (.done [727,814,690,233,369])
(.fork (.fork (.fork (.done [466,396,341])
(.fork (.done [466,846,690,224,0,308])
(.done [466,210,149,369])))
(.done [466,857,373]))
(.done [466,846,658,482,369])))))
(.fork (.done [727,814,690,233,590,268])
(.fork (.fork (.done [727,673,369])
(.done [866,760,105,306,369]))
(.done [551,760,369])))))
private theorem test22229d15 : verify pool buyer (upper buyer) 22229 15 path22229d15=true := by decide +kernel
theorem proof22229d15 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22229 (2^15) :=
  NativeUpperPathAPI.sound inv fund test22229d15
end CollatzConjecture.NativeUpperForest

namespace CollatzConjecture.NativeUpperForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeUpperForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path14037d14 : Tree := (.done [727,644,786])
private theorem test14037d14 : verify pool buyer (upper buyer) 14037 14 path14037d14=true := by decide +kernel
theorem proof14037d14 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14037 (2^14) :=
  NativeUpperPathAPI.sound inv fund test14037d14
private def path3797d12 : Tree := (.fork (.done [727,644,786])
(.fork (.fork (.done [727,814,658,268])
(.fork (.fork (.done [727,814,855,369])
(.done [727,824,369]))
(.done [727,644,226,44,369])))
(.fork (.fork (.done [727,814,658,268])
(.done [727,814,880,268]))
(.fork (.done [727,814,559,757])
(.fork (.done [727,814,658,268])
(.done [727,814,880,268]))))))
private theorem test3797d12 : verify pool buyer (upper buyer) 3797 12 path3797d12=true := by decide +kernel
theorem proof3797d12 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3797 (2^12) :=
  NativeUpperPathAPI.sound inv fund test3797d12
private def path469d9 : Tree := (.done [466,204,346,264,532,690,224,308])
private theorem test469d9 : verify pool buyer (upper buyer) 469 9 path469d9=true := by decide +kernel
theorem proof469d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 469 (2^9) :=
  NativeUpperPathAPI.sound inv fund test469d9
private def path53d6 : Tree := (.fork (.done [790,643,553,690,224,308])
(.fork (.fork (.done [231,816,735])
(.done [833,816,533]))
(.done [727,632,288,346,264,883])))
private theorem test53d6 : verify pool buyer (upper buyer) 53 6 path53d6=true := by decide +kernel
theorem proof53d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 53 (2^6) :=
  NativeUpperPathAPI.sound inv fund test53d6
private def path13d5 : Tree := (.fork (.fork (.fork (.fork (.done [466,518,853,835,811,658,369])
(.done [466,833,594,549,532,690,658,369]))
(.fork (.fork (.fork (.fork (.done [466,518,846,690,658,369])
(.done [466,648,137,532,811,658,369]))
(.fork (.done [466,833,853,390,854,658,369])
(.fork (.done [727,865,532,690,658,369])
(.done [727,865,532,706]))))
(.fork (.done [727,217,853,532,811,658,369])
(.done [727,217,853,532,690,658,369])))
(.fork (.done [466,833,816,644,811,658,369])
(.done [466,833,816,532,690,658,369]))))
(.fork (.fork (.done [466,833,816,361,690,105,854,658,369])
(.done [466,833,829,390,219,603,658,369]))
(.done [744,862,853,835,811,658,369])))
(.done [457,318,151,670,472,586,658,369]))
private theorem test13d5 : verify pool buyer (upper buyer) 13 5 path13d5=true := by decide +kernel
theorem proof13d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^5) :=
  NativeUpperPathAPI.sound inv fund test13d5
private def path29d6 : Tree := (.done [727,510,465,439,853,557,645,268])
private theorem test29d6 : verify pool buyer (upper buyer) 29 6 path29d6=true := by decide +kernel
theorem proof29d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29 (2^6) :=
  NativeUpperPathAPI.sound inv fund test29d6
private def path61d8 : Tree := (.fork (.fork (.done [744,830,520,603,658,369])
(.fork (.done [652,582,553,841,268])
(.fork (.fork (.done [744,862,553,575,515,268])
(.done [744,788,258,835,338,785,658,369]))
(.done [727,355,645,587,268]))))
(.fork (.fork (.done [652,582,549,142,425,572,268])
(.done [727,830,520,603,658,369]))
(.fork (.fork (.done [727,788,520,603,658,369])
(.fork (.fork (.done [868,747,142,757])
(.done [727,788,194,4,896,854,658,369]))
(.done [727,788,194,369])))
(.fork (.fork (.done [665,553,575,484,627,85,658,369])
(.done [727,788,520,603,658,369]))
(.fork (.done [316,816,841,268])
(.fork (.done [727,267,553,786,487])
(.done [654,553,841,85,658,369])))))))
private theorem test61d8 : verify pool buyer (upper buyer) 61 8 path61d8=true := by decide +kernel
theorem proof61d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 61 (2^8) :=
  NativeUpperPathAPI.sound inv fund test61d8
private def path189d9 : Tree := (.done [744,788,520,603,658,369])
private theorem test189d9 : verify pool buyer (upper buyer) 189 9 path189d9=true := by decide +kernel
theorem proof189d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 189 (2^9) :=
  NativeUpperPathAPI.sound inv fund test189d9
private def path445d11 : Tree := (.fork (.fork (.fork (.done [648,587,527,143,268])
(.fork (.fork (.fork (.fork (.done [866,286,268])
(.done [592,194,268]))
(.done [592,553,786,85]))
(.done [502,194,570,568,527,881,268]))
(.done [648,548,268])))
(.fork (.fork (.done [866,553,720,171,568,527,143,268])
(.done [648,587,527,143,268]))
(.done [866,553,575,658,369])))
(.done [502,346,264,658,369]))
private theorem test445d11 : verify pool buyer (upper buyer) 445 11 path445d11=true := by decide +kernel
theorem proof445d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 445 (2^11) :=
  NativeUpperPathAPI.sound inv fund test445d11
private def path1469d11 : Tree := (.fork (.fork (.done [652,582,43,367])
(.done [648,390]))
(.fork (.done [592,194,570,620,881,658,369])
(.fork (.fork (.done [648,390,218,77,603])
(.fork (.fork (.fork (.done [727,346])
(.done [582,142,570,335]))
(.done [694,728,134,884]))
(.fork (.done [694,630,812])
(.fork (.done [648,96])
(.done [727,594])))))
(.done [866,766,556]))))
private theorem test1469d11 : verify pool buyer (upper buyer) 1469 11 path1469d11=true := by decide +kernel
theorem proof1469d11 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1469 (2^11) :=
  NativeUpperPathAPI.sound inv fund test1469d11
private def path957d10 : Tree := (.fork (.fork (.fork (.done [648,644,533,658,369])
(.done [652,582,658,369]))
(.done [648,673,424,143,268]))
(.done [744,830,346,264,658,369]))
private theorem test957d10 : verify pool buyer (upper buyer) 957 10 path957d10=true := by decide +kernel
theorem proof957d10 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 957 (2^10) :=
  NativeUpperPathAPI.sound inv fund test957d10
private def path125d7 : Tree := (.done [727,730,418,190,361,532,690,658,369])
private theorem test125d7 : verify pool buyer (upper buyer) 125 7 path125d7=true := by decide +kernel
theorem proof125d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 125 (2^7) :=
  NativeUpperPathAPI.sound inv fund test125d7
private def path3d4 : Tree := (.fork (.fork (.fork (.done [727,632,499,294,594,326,732])
(.done [466,460,909,656,553]))
(.fork (.fork (.fork (.done [743,294,549])
(.done [743,518,439]))
(.fork (.done [743,294,853,142,268])
(.done [466,833,549,734,142,268])))
(.fork (.done [743,518,439])
(.done [743,656,549]))))
(.fork (.fork (.fork (.done [727,630,361,532])
(.fork (.done [466,648,880,735,854])
(.done [727,814,724,264,883])))
(.fork (.done [727,294,361,883])
(.done [466,648,880,587,367,883])))
(.fork (.done [770,656,553,361,532])
(.fork (.done [727,217,258,557])
(.done [727,217,594,835,786,366,677])))))
private theorem test3d4 : verify pool buyer (upper buyer) 3 4 path3d4=true := by decide +kernel
theorem proof3d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^4) :=
  NativeUpperPathAPI.sound inv fund test3d4
private def path11d6 : Tree := (.done [727,294,853,892,670,472,734,587,677])
private theorem test11d6 : verify pool buyer (upper buyer) 11 6 path11d6=true := by decide +kernel
theorem proof11d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^6) :=
  NativeUpperPathAPI.sound inv fund test11d6
private def path43d7 : Tree := (.fork (.done [244,862,346,264,883])
(.fork (.done [466,788,670,472,734,587,364,677])
(.fork (.fork (.done [466,648,816,734,369])
(.done [466,648,749,365,369]))
(.done [727,553,884,448,164]))))
private theorem test43d7 : verify pool buyer (upper buyer) 43 7 path43d7=true := by decide +kernel
theorem proof43d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 43 (2^7) :=
  NativeUpperPathAPI.sound inv fund test43d7
private def path107d7 : Tree := (.fork (.fork (.fork (.fork (.done [466,788,880,299])
(.done [466,833,263,880,268]))
(.done [466,833,263,346,264,883]))
(.fork (.done [466,788,594,549,143,571,677])
(.done [518,439,594,677])))
(.fork (.fork (.done [582,747,549,235,895,268])
(.fork (.fork (.done [582,589,341,677])
(.fork (.done [466,648,346,678])
(.done [466,648,346,811])))
(.fork (.done [412,553,778,603])
(.done [466,648,346,678]))))
(.done [466,648,346,264,883])))
private theorem test107d7 : verify pool buyer (upper buyer) 107 7 path107d7=true := by decide +kernel
theorem proof107d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 107 (2^7) :=
  NativeUpperPathAPI.sound inv fund test107d7
end CollatzConjecture.NativeUpperForest
