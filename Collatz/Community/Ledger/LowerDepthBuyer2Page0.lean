import Collatz.Community.Ledger.LowerDepthBuyer2Forms
namespace CollatzConjecture.LowerDepthBuyer2Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer2Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d3 : Tree := (.fork (.done [422,265,349,392,407,341])
(.done [196,298]))
private theorem test0d3 : verify pool buyer (upper buyer) 0 3 path0d3=true := by decide +kernel
theorem proof0d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^3) :=
  NativeUpperPathAPI.sound inv fund test0d3
private def path4d4 : Tree := (.done [422,265,349,8,291])
private theorem test4d4 : verify pool buyer (upper buyer) 4 4 path4d4=true := by decide +kernel
theorem proof4d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^4) :=
  NativeUpperPathAPI.sound inv fund test4d4
private def path12d6 : Tree := (.fork (.fork (.done [279,56,391])
(.fork (.fork (.fork (.done [196,353,294,366,310,66])
(.done [409]))
(.done [196,287,429,206,227]))
(.fork (.done [196,353,294,366,310,66])
(.done [409]))))
(.fork (.done [196,415,240,73,366,310,66])
(.done [196,287,319])))
private theorem test12d6 : verify pool buyer (upper buyer) 12 6 path12d6=true := by decide +kernel
theorem proof12d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^6) :=
  NativeUpperPathAPI.sound inv fund test12d6
private def path44d6 : Tree := (.fork (.fork (.done [196,136,341])
(.fork (.done [196,199,98,117,381,77,341])
(.done [425,341])))
(.fork (.fork (.fork (.done [196,154,88,95,277])
(.done [305,246]))
(.fork (.done [196,136,341])
(.done [])))
(.fork (.done [196,136,341])
(.done [206,227]))))
private theorem test44d6 : verify pool buyer (upper buyer) 44 6 path44d6=true := by decide +kernel
theorem proof44d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 44 (2^6) :=
  NativeUpperPathAPI.sound inv fund test44d6
private def path28d5 : Tree := (.fork (.fork (.done [196,287,206,227])
(.done [196,432,182,257,294,342]))
(.fork (.fork (.fork (.fork (.done [43,252,326])
(.fork (.done [279])
(.done [422,54])))
(.fork (.done [422,54])
(.done [196,398])))
(.done [196,136,118,63]))
(.fork (.done [422,54])
(.fork (.fork (.done [406,393,341])
(.done [196,379,144,44]))
(.done [196,379,161,70,342])))))
private theorem test28d5 : verify pool buyer (upper buyer) 28 5 path28d5=true := by decide +kernel
theorem proof28d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28 (2^5) :=
  NativeUpperPathAPI.sound inv fund test28d5
private def path2d2 : Tree := (.done [196])
private theorem test2d2 : verify pool buyer (upper buyer) 2 2 path2d2=true := by decide +kernel
theorem proof2d2 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^2) :=
  NativeUpperPathAPI.sound inv fund test2d2
private def path1d6 : Tree := (.fork (.fork (.fork (.done [196,409,318,419,88,339,56,391])
(.done [196,287,252,371,288,149,339,56,391]))
(.fork (.fork (.fork (.fork (.done [196,365,17,341])
(.fork (.done [196,401,80,339,56,391])
(.done [196,379,211,149,339,56,391])))
(.fork (.done [425,419,88,339,56,391])
(.done [196,379,288,149,339,56,391])))
(.fork (.done [196,379,288,149,339,56,391])
(.done [425,419,88,339,56,391])))
(.done [196])))
(.fork (.done [196])
(.done [425,419,88,339,56,391])))
private theorem test1d6 : verify pool buyer (upper buyer) 1 6 path1d6=true := by decide +kernel
theorem proof1d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^6) :=
  NativeUpperPathAPI.sound inv fund test1d6
private def path33d6 : Tree := (.fork (.fork (.fork (.done [196,379,405,387,141,217,172,229])
(.fork (.fork (.done [196,388,273,268,56,391])
(.done [422,317,95,277]))
(.done [196,284,344])))
(.fork (.done [196,379,405,387,141,217,190,229])
(.fork (.done [196,379,204,400,306,187,90,23,339,56,391])
(.done [196,136,4,30,341]))))
(.done [196]))
private theorem test33d6 : verify pool buyer (upper buyer) 33 6 path33d6=true := by decide +kernel
theorem proof33d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 33 (2^6) :=
  NativeUpperPathAPI.sound inv fund test33d6
private def path17d5 : Tree := (.fork (.done [196])
(.fork (.fork (.fork (.fork (.done [196,379,397,95,344])
(.done [196,379,420,6,354,347,344]))
(.done [422,46,56,391]))
(.done [196,287,321]))
(.fork (.fork (.fork (.done [422,341])
(.done [26,341]))
(.fork (.done [196,379,405,387])
(.done [425,124,6,138,354,344])))
(.fork (.done [196,379,405,387])
(.done [196,379,288,135,103,222,56,391])))))
private theorem test17d5 : verify pool buyer (upper buyer) 17 5 path17d5=true := by decide +kernel
theorem proof17d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^5) :=
  NativeUpperPathAPI.sound inv fund test17d5
private def path9d6 : Tree := (.fork (.fork (.fork (.fork (.done [354,277])
(.done [196,379,420,125,341]))
(.done [196,242,260,277]))
(.fork (.done [196,114,344])
(.done [196,114,277])))
(.fork (.done [196,275,298])
(.fork (.done [163,167])
(.fork (.fork (.done [196,275,78])
(.done [196,287,219,229]))
(.fork (.fork (.done [196,287])
(.done [196,275,78]))
(.done [196,379,351,239]))))))
private theorem test9d6 : verify pool buyer (upper buyer) 9 6 path9d6=true := by decide +kernel
theorem proof9d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^6) :=
  NativeUpperPathAPI.sound inv fund test9d6
private def path41d8 : Tree := (.fork (.fork (.done [196,398,278,419,376,344])
(.fork (.done [196,275,298])
(.fork (.done [196,275,298,64,15])
(.fork (.done [196,379,430,158])
(.done [425])))))
(.fork (.fork (.done [196,126,206,227])
(.fork (.fork (.done [196,409])
(.done [196,49,296,61,246]))
(.done [10,341])))
(.fork (.fork (.fork (.done [196,126])
(.done [196,275,298]))
(.done [196,126,206,227]))
(.fork (.fork (.done [196,398,230,250,244,360,74,134,222,56,391])
(.done [196,409,402]))
(.done [427,165,46,56,391])))))
private theorem test41d8 : verify pool buyer (upper buyer) 41 8 path41d8=true := by decide +kernel
theorem proof41d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 41 (2^8) :=
  NativeUpperPathAPI.sound inv fund test41d8
private def path169d8 : Tree := (.fork (.fork (.done [196,379,387,248,270,168])
(.done [196,379,420,125,341]))
(.fork (.done [425,33,307,19,222,56,391])
(.fork (.done [26,124,6,222,56,391])
(.done [26,401,363,105,222,56,391]))))
private theorem test169d8 : verify pool buyer (upper buyer) 169 8 path169d8=true := by decide +kernel
theorem proof169d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 169 (2^8) :=
  NativeUpperPathAPI.sound inv fund test169d8
private def path105d8 : Tree := (.fork (.fork (.fork (.fork (.done [196,379,288,382,90,23,34,339,56,391])
(.done [196,379,294,240,158]))
(.done [196,379,387,141,248,322]))
(.fork (.done [196,287,354,262,277])
(.done [196,287,158])))
(.fork (.fork (.fork (.fork (.done [243,396,366])
(.done [196,109,344]))
(.fork (.done [379,204,178,315,87])
(.done [379,387,336,411,28,322])))
(.fork (.fork (.done [379,146,142,344])
(.done [396,354,344]))
(.done [196,109,344])))
(.done [196,379,405,387,141,248,322])))
private theorem test105d8 : verify pool buyer (upper buyer) 105 8 path105d8=true := by decide +kernel
theorem proof105d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 105 (2^8) :=
  NativeUpperPathAPI.sound inv fund test105d8
end CollatzConjecture.LowerDepthBuyer2Forest

namespace CollatzConjecture.LowerDepthBuyer2Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer2Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path233d8 : Tree := (.fork (.fork (.fork (.fork (.done [425,95,377,417,277])
(.done [196,379,281,242,277]))
(.fork (.done [196,409,394,385])
(.done [196,284,344])))
(.fork (.fork (.done [196,287,335,229])
(.done [196,379,387,141,322]))
(.fork (.done [196,379,387,336,217,322])
(.done [196,126,321]))))
(.fork (.fork (.done [196,379,288,202,339,56,391])
(.done [425,95,277]))
(.fork (.fork (.done [425,95,377,339,56,391])
(.done [425,95,277]))
(.done [425,190,229]))))
private theorem test233d8 : verify pool buyer (upper buyer) 233 8 path233d8=true := by decide +kernel
theorem proof233d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 233 (2^8) :=
  NativeUpperPathAPI.sound inv fund test233d8
private def path25d5 : Tree := (.done [196])
private theorem test25d5 : verify pool buyer (upper buyer) 25 5 path25d5=true := by decide +kernel
theorem proof25d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^5) :=
  NativeUpperPathAPI.sound inv fund test25d5
private def path5d4 : Tree := (.done [196])
private theorem test5d4 : verify pool buyer (upper buyer) 5 4 path5d4=true := by decide +kernel
theorem proof5d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^4) :=
  NativeUpperPathAPI.sound inv fund test5d4
private def path13d5 : Tree := (.fork (.done [196,379,420,125,349,291])
(.fork (.fork (.done [])
(.done [196,274]))
(.fork (.done [10,341])
(.done [196,305,124,6,56,391]))))
private theorem test13d5 : verify pool buyer (upper buyer) 13 5 path13d5=true := by decide +kernel
theorem proof13d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^5) :=
  NativeUpperPathAPI.sound inv fund test13d5
private def path29d6 : Tree := (.fork (.fork (.done [114,262,277])
(.done [196,365,406,393,291]))
(.fork (.done [196,379,288,215,358,339,56,391])
(.fork (.fork (.done [311,208,123,121])
(.done [365,406,393,291]))
(.done [196,274,292]))))
private theorem test29d6 : verify pool buyer (upper buyer) 29 6 path29d6=true := by decide +kernel
theorem proof29d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 29 (2^6) :=
  NativeUpperPathAPI.sound inv fund test29d6
private def path61d6 : Tree := (.fork (.fork (.done [196,379,405,387])
(.fork (.fork (.done [41,330,53,344])
(.done [196,379,267,51,185,213,344]))
(.fork (.fork (.done [196,287,409])
(.fork (.done [196,109,262,277])
(.fork (.fork (.done [154,344])
(.fork (.done [305,95,277])
(.done [305,330,111,277])))
(.done [196,109,129,262,277]))))
(.done [25,84,89,356,344]))))
(.done [26,349,291]))
private theorem test61d6 : verify pool buyer (upper buyer) 61 6 path61d6=true := by decide +kernel
theorem proof61d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 61 (2^6) :=
  NativeUpperPathAPI.sound inv fund test61d6
private def path3d5 : Tree := (.fork (.fork (.done [196,158,275])
(.done [425]))
(.fork (.fork (.fork (.done [425])
(.fork (.done [196,233,294,82,254])
(.done [196,136,58,63])))
(.fork (.done [196,379,235,368,254,180])
(.fork (.done [80,195,56,391])
(.done [196,398,278,404,351,366,68]))))
(.done [196,287,150,224,246])))
private theorem test3d5 : verify pool buyer (upper buyer) 3 5 path3d5=true := by decide +kernel
theorem proof3d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^5) :=
  NativeUpperPathAPI.sound inv fund test3d5
private def path19d5 : Tree := (.fork (.fork (.fork (.done [196,284,344])
(.done [196,287,319,394,385]))
(.done [196,379,412,220,366,254,274]))
(.fork (.fork (.fork (.done [196,366,181,301,274])
(.fork (.done [196,379,193,100,324,255,310])
(.fork (.fork (.done [196,379,156,344])
(.done [196,109,344]))
(.done [196,379,161,97,372,255]))))
(.fork (.done [196,379,288,222,56,391])
(.fork (.done [196,109,344])
(.fork (.done [196,274])
(.done [196,287,150,3,309,36,107,333,319])))))
(.fork (.done [196,379,430,145,221,274])
(.done [196,287,319,408]))))
private theorem test19d5 : verify pool buyer (upper buyer) 19 5 path19d5=true := by decide +kernel
theorem proof19d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 19 (2^5) :=
  NativeUpperPathAPI.sound inv fund test19d5
private def path11d5 : Tree := (.fork (.fork (.done [196,398,278,170,130,282,354,344])
(.fork (.fork (.done [196,287,252,25,356,344])
(.done [196,379,200,259,237,344]))
(.fork (.done [196,379,132,329,387,402])
(.fork (.done [196,109,355,356,344])
(.done [196,109,355,92,344])))))
(.fork (.fork (.fork (.done [26,341])
(.done [196,379,170,38,375,175,257,387,409,318]))
(.done [189,341]))
(.fork (.done [196,379,170,130,282,354,344])
(.done [196,158]))))
private theorem test11d5 : verify pool buyer (upper buyer) 11 5 path11d5=true := by decide +kernel
theorem proof11d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^5) :=
  NativeUpperPathAPI.sound inv fund test11d5
private def path27d5 : Tree := (.fork (.fork (.fork (.done [196,379,420,125,401,112,177,339,56,391])
(.fork (.fork (.done [408,168,14])
(.done [319]))
(.done [26,4,153,341])))
(.fork (.done [196,379,420,125,401,312,21,138,56,391])
(.done [196,287,319,408,168])))
(.fork (.fork (.fork (.done [196,136,58,63])
(.done [196,287,319,408,168]))
(.fork (.done [196,379,288,202,56,391])
(.done [196,379,302,56,391])))
(.fork (.done [196,401,382,80,56,391])
(.fork (.done [196,287,321])
(.fork (.done [196,124,354,344])
(.done [196,326,0,12,298,402]))))))
private theorem test27d5 : verify pool buyer (upper buyer) 27 5 path27d5=true := by decide +kernel
theorem proof27d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 27 (2^5) :=
  NativeUpperPathAPI.sound inv fund test27d5
private def path7d3 : Tree := (.done [196])
private theorem test7d3 : verify pool buyer (upper buyer) 7 3 path7d3=true := by decide +kernel
theorem proof7d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^3) :=
  NativeUpperPathAPI.sound inv fund test7d3
end CollatzConjecture.LowerDepthBuyer2Forest
