import Collatz.Community.Ledger.Profile31FirstForms
namespace CollatzConjecture.Profile31FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d3 : Tree := (.fork (.fork (.fork (.done [239,196,448,22])
(.done [446,381,163]))
(.done [430,368,148]))
(.fork (.done [239,196,448,228,163])
(.done [239,196,262,169,448,228,163])))
private theorem test0d3 : verify pool buyer (upper buyer) 0 3 path0d3=true := by decide +kernel
theorem proof0d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^3) :=
  NativeUpperPathAPI.sound inv fund test0d3
private def path4d5 : Tree := (.fork (.fork (.done [16])
(.done [196,448,22]))
(.fork (.fork (.fork (.done [430,368,148])
(.done [126,122,448,22]))
(.fork (.fork (.done [196,507,297,163])
(.done [101,377,63,446,381,163]))
(.done [63,105,153,396,163])))
(.fork (.done [126,122,448,22])
(.done [430,368,148]))))
private theorem test4d5 : verify pool buyer (upper buyer) 4 5 path4d5=true := by decide +kernel
theorem proof4d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^5) :=
  NativeUpperPathAPI.sound inv fund test4d5
private def path20d5 : Tree := (.fork (.fork (.done [415,417,213,387,434])
(.done [239,404,228,163]))
(.fork (.fork (.done [239,404,228,163])
(.fork (.fork (.done [16,228,163])
(.fork (.done [430,368,148,106,480])
(.done [415,34,317,267,439])))
(.done [16,393,163])))
(.fork (.done [415,413,213,277])
(.fork (.done [415])
(.done [16])))))
private theorem test20d5 : verify pool buyer (upper buyer) 20 5 path20d5=true := by decide +kernel
theorem proof20d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^5) :=
  NativeUpperPathAPI.sound inv fund test20d5
private def path12d5 : Tree := (.fork (.fork (.done [430,368,148,228,163])
(.fork (.fork (.fork (.done [105,362,427,475,163])
(.done [105,477,286,81,394,163]))
(.fork (.done [430,368,148,156])
(.done [78,308,163])))
(.fork (.done [278,1,361,256,448,22,164,480])
(.done [444,208,475,163]))))
(.fork (.fork (.done [430,368,148,228,163])
(.done [224,341]))
(.fork (.done [105,477,206,247,393,163])
(.fork (.done [224,341,228,163])
(.fork (.done [446,427,475,163])
(.done [444,208,475,163]))))))
private theorem test12d5 : verify pool buyer (upper buyer) 12 5 path12d5=true := by decide +kernel
theorem proof12d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^5) :=
  NativeUpperPathAPI.sound inv fund test12d5
private def path28d5 : Tree := (.fork (.done [430,368,148,228,163])
(.fork (.fork (.fork (.fork (.done [105,214,241,443])
(.fork (.done [199,18,388,300,111,484])
(.fork (.done [199,18,474,133,381,163])
(.done [510,302,388]))))
(.fork (.fork (.done [105,475])
(.done [203,327,230,163]))
(.done [105,475,232,291,18,230,163])))
(.done [105,133,381,163]))
(.done [105,427,475,106,480])))
private theorem test28d5 : verify pool buyer (upper buyer) 28 5 path28d5=true := by decide +kernel
theorem proof28d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 28 (2^5) :=
  NativeUpperPathAPI.sound inv fund test28d5
private def path2d3 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [430,368,148,228,163])
(.fork (.done [16,76,151,405,507,432,163])
(.done [16,10,56,98,507,432,163])))
(.done [446,475,163]))
(.done [415,413,213,446,475,163]))
(.fork (.done [446,475,163])
(.fork (.done [430,368,148,228,194,475,163])
(.fork (.fork (.done [430,368,148,90,128,499,247,393,163])
(.done [16,204,350,446,475,163]))
(.done [415,413,213,446,475,163])))))
(.fork (.fork (.fork (.done [415,94,213,446,475,163])
(.done [430,368,148,446,475,163]))
(.fork (.done [239,457,446,475,163])
(.fork (.done [415])
(.done [430,368,148,277]))))
(.done [415,413,213,446,475,163])))
private theorem test2d3 : verify pool buyer (upper buyer) 2 3 path2d3=true := by decide +kernel
theorem proof2d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^3) :=
  NativeUpperPathAPI.sound inv fund test2d3
private def path6d7 : Tree := (.fork (.fork (.done [9,63,448,22,270,74,425,352,216,295,229])
(.fork (.fork (.done [9,63,444,264,195,163])
(.done [9,63,446,475,442,143,379]))
(.done [9,63,446,475,270,74,425,45,480])))
(.fork (.fork (.fork (.done [226,236,190,269,270,74,425,480])
(.fork (.done [89,78,308,163])
(.done [199,255,387,480])))
(.done [430,368,148,448,480]))
(.done [448,22,164,249,187,480])))
private theorem test6d7 : verify pool buyer (upper buyer) 6 7 path6d7=true := by decide +kernel
theorem proof6d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^7) :=
  NativeUpperPathAPI.sound inv fund test6d7
private def path70d7 : Tree := (.fork (.fork (.fork (.done [430,368,148,448,22,327,480])
(.fork (.fork (.done [430,368,148,507,354])
(.fork (.done [430,368,148,387,15,117,40])
(.done [430,368,148,277])))
(.fork (.done [430,368,148,387,15,299,109,40])
(.done [197,92,164,249,163]))))
(.done [9,16,390,128,170,24,28,423,379,480]))
(.fork (.fork (.done [430,368,148,448,22,392,323,229])
(.fork (.done [239,457,392,323,163])
(.done [199,306,409,65,265,427,381,163])))
(.fork (.done [146,255,448,22,392,323,295,229])
(.fork (.done [146,255,448,22,392,323,265,293,381,163])
(.done [146,255,448,22,392,323,229])))))
private theorem test70d7 : verify pool buyer (upper buyer) 70 7 path70d7=true := by decide +kernel
theorem proof70d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 70 (2^7) :=
  NativeUpperPathAPI.sound inv fund test70d7
private def path38d6 : Tree := (.done [430,368,148,448,45,480])
private theorem test38d6 : verify pool buyer (upper buyer) 38 6 path38d6=true := by decide +kernel
theorem proof38d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 38 (2^6) :=
  NativeUpperPathAPI.sound inv fund test38d6
private def path22d7 : Tree := (.fork (.done [9,16,233,245])
(.fork (.done [9,16,163])
(.done [239,196,446,475,163])))
private theorem test22d7 : verify pool buyer (upper buyer) 22 7 path22d7=true := by decide +kernel
theorem proof22d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22 (2^7) :=
  NativeUpperPathAPI.sound inv fund test22d7
private def path86d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [17,382,234,69])
(.fork (.done [17,382,234,163])
(.done [199,5,421,390,128,285,58,499,163])))
(.done [239,196,446,475,245]))
(.fork (.fork (.done [126,122,120,211,163])
(.done [126,122,120,211,154]))
(.fork (.done [126,122,446,66,381,163])
(.done [126,122,446,381,163]))))
(.fork (.done [239,196,446,475,245])
(.fork (.done [239,196,446,475,340,50,352,400,134,503,48,195,163])
(.done [126,122,446,195,163]))))
(.fork (.done [239,196,446,475,245])
(.fork (.fork (.done [239,196,446,475,245,347,483,154])
(.done [239,196,446,173,399,381,163]))
(.fork (.done [199,233,163])
(.done [9,16,61,163])))))
private theorem test86d7 : verify pool buyer (upper buyer) 86 7 path86d7=true := by decide +kernel
theorem proof86d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 86 (2^7) :=
  NativeUpperPathAPI.sound inv fund test86d7
end CollatzConjecture.Profile31FirstForest

namespace CollatzConjecture.Profile31FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path54d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [146,282,233,392,323,139,379,163])
(.done [9,387,15,299,109,116,434]))
(.fork (.done [7,458,441,103,139,379])
(.done [126,122,404,508,244])))
(.done [126,122,446,475,390,128,139,379,163]))
(.fork (.fork (.fork (.done [239,196,404,163])
(.done [239,196,277]))
(.done [239,164,38,31,163]))
(.fork (.done [239,196,387,312,467])
(.done [239,196,277]))))
(.fork (.done [239,196,448,22,164,38,163])
(.done [239,196,387,467])))
private theorem test54d6 : verify pool buyer (upper buyer) 54 6 path54d6=true := by decide +kernel
theorem proof54d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 54 (2^6) :=
  NativeUpperPathAPI.sound inv fund test54d6
private def path14d7 : Tree := (.fork (.fork (.fork (.done [226,490,374,250,144,436,54])
(.done [289,82,125,406,367,382,234,137,259,167,436,54]))
(.done [430,368,148,105,195,163]))
(.fork (.fork (.done [430,368,148,387,45,480])
(.done [430,368,148,105,195,163]))
(.fork (.fork (.done [430,148,23,45,480])
(.done [430,148,387,45,480]))
(.fork (.done [430,148,212])
(.done [199,408])))))
private theorem test14d7 : verify pool buyer (upper buyer) 14 7 path14d7=true := by decide +kernel
theorem proof14d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^7) :=
  NativeUpperPathAPI.sound inv fund test14d7
private def path78d7 : Tree := (.fork (.fork (.fork (.done [239,196,105,475,392,499,294,217,353,465,182,229])
(.fork (.done [239,196,105,475,45,480])
(.done [430,148,61,161,45,480])))
(.fork (.done [239,196,120,70,244,219,508])
(.done [239,196,446,475,392,246,285,473,294,372,114,182,229])))
(.fork (.fork (.fork (.done [239,196,446,475,324,229])
(.fork (.done [239,196,53])
(.done [239,196,53,219,508])))
(.fork (.done [239,196,53,219,508])
(.done [239,196,53])))
(.fork (.done [239,196,446,475,270,425,45,480])
(.fork (.done [239,196,105,398,381,163])
(.done [239,196,446,475,436,54])))))
private theorem test78d7 : verify pool buyer (upper buyer) 78 7 path78d7=true := by decide +kernel
theorem proof78d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 78 (2^7) :=
  NativeUpperPathAPI.sound inv fund test78d7
private def path46d6 : Tree := (.fork (.done [430,368,148,23,449,446,475,228,505,464,352,216,295,163])
(.fork (.fork (.done [430,368,148,277,184,331,163])
(.fork (.fork (.done [430,368,148,446,475,390,370,113,215,163])
(.done [430,368,148,105,133,381,163]))
(.done [430,368,148,446,475,184,331,318,294,462,195,163])))
(.done [239,196,78,308,163])))
private theorem test46d6 : verify pool buyer (upper buyer) 46 6 path46d6=true := by decide +kernel
theorem proof46d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 46 (2^6) :=
  NativeUpperPathAPI.sound inv fund test46d6
private def path30d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [193,16,23,45,163])
(.fork (.done [239,196,446,118,479,195,163])
(.done [193,16,23,163])))
(.fork (.done [239,196,120,70])
(.done [239,196,444,500,195,163])))
(.done [226,189,446,475,228,27,319,163]))
(.fork (.fork (.done [239,196,446,475,228,163])
(.done [239,196,446,475,509]))
(.fork (.done [239,196,446,475,319,163])
(.fork (.done [239,196,446,475,509])
(.done [239,196,446,461,396,163])))))
(.done [239,196,448,45,480]))
(.fork (.fork (.done [239,196,448,45,480])
(.done [239,196,444,396,163]))
(.done [239,196,105,500,195,163])))
private theorem test30d6 : verify pool buyer (upper buyer) 30 6 path30d6=true := by decide +kernel
theorem proof30d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30 (2^6) :=
  NativeUpperPathAPI.sound inv fund test30d6
private def path62d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.fork (.done [199,131,320,323,195])
(.done [199,385,233,392,246,323,195]))
(.fork (.done [16,163])
(.done [203,3,345,163])))
(.done [430,368,148,23,163]))
(.fork (.done [430,368,148,444,180,396,163])
(.done [430,368,148,343,163])))
(.done [430,368,148,105,500,195,163]))
(.done [430,368,148,23,45,480]))
private theorem test62d6 : verify pool buyer (upper buyer) 62 6 path62d6=true := by decide +kernel
theorem proof62d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 62 (2^6) :=
  NativeUpperPathAPI.sound inv fund test62d6
private def path1d2 : Tree := (.fork (.done [430,368,148])
(.fork (.done [430,368,148,17,415,413,213,448,22])
(.done [430,368,148,444,208,475,163])))
private theorem test1d2 : verify pool buyer (upper buyer) 1 2 path1d2=true := by decide +kernel
theorem proof1d2 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^2) :=
  NativeUpperPathAPI.sound inv fund test1d2
private def path3d5 : Tree := (.fork (.fork (.fork (.done [16,214,378,142,443])
(.done [16,214,142,443]))
(.fork (.done [62,105,338,460,475])
(.done [16,448,22,327,163])))
(.fork (.done [16,448,22])
(.done [430,368,148,336,223,13,454,495,448,22])))
private theorem test3d5 : verify pool buyer (upper buyer) 3 5 path3d5=true := by decide +kernel
theorem proof3d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^5) :=
  NativeUpperPathAPI.sound inv fund test3d5
private def path19d5 : Tree := (.fork (.fork (.fork (.done [16,214,138,496,33,2,393])
(.fork (.done [430,368,148,446,310,475])
(.done [430,368,148,446,310,427,475])))
(.fork (.done [415,94,213,448,22])
(.done [415,413,448,22])))
(.fork (.fork (.fork (.done [415,34,213,123,233])
(.done [415,34,213,448,22]))
(.fork (.done [430,368,148,446,365,310,20,243,163])
(.done [430,368,148,446,310,20,243,163])))
(.fork (.done [415,94,213,448,22])
(.done [444,500,475]))))
private theorem test19d5 : verify pool buyer (upper buyer) 19 5 path19d5=true := by decide +kernel
theorem proof19d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 19 (2^5) :=
  NativeUpperPathAPI.sound inv fund test19d5
private def path11d4 : Tree := (.fork (.done [430,368,148,444,208,475])
(.fork (.done [16,444,208,475,402,506,448,22])
(.fork (.done [430,368,148,86,253,488,512,335,448,22])
(.done [415,413,448,22]))))
private theorem test11d4 : verify pool buyer (upper buyer) 11 4 path11d4=true := by decide +kernel
theorem proof11d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^4) :=
  NativeUpperPathAPI.sound inv fund test11d4
private def path7d4 : Tree := (.fork (.fork (.fork (.done [415,34])
(.done [328,419,252,261,269,335,197,444,208,475]))
(.fork (.fork (.fork (.done [348,43,448,22,333,315])
(.fork (.done [415,413,47,159,305,486,493])
(.done [178,72,281,334,268])))
(.fork (.done [16,97,282,470,139,142,443])
(.done [348,43,334])))
(.fork (.done [450,411,163])
(.fork (.done [16,214,142,443])
(.fork (.done [16])
(.done [348,43,9,196]))))))
(.fork (.done [178,72,281,387,273])
(.fork (.fork (.done [199,320,233])
(.done [178,72,169,515,260,490]))
(.done [415,417,213,105,500,427,475]))))
private theorem test7d4 : verify pool buyer (upper buyer) 7 4 path7d4=true := by decide +kernel
theorem proof7d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^4) :=
  NativeUpperPathAPI.sound inv fund test7d4
end CollatzConjecture.Profile31FirstForest

namespace CollatzConjecture.Profile31FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile31FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path15d4 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [415,413,189,491,468,85,335,277])
(.done [275,315,277]))
(.fork (.done [453,177,36,404])
(.done [196,141,404])))
(.done [16,474,209,445,448,22]))
(.fork (.done [430,368,148,196,141,277])
(.done [415,144,359,94,213,448,22])))
(.fork (.fork (.done [415,413,220,357,175,201,448,22])
(.fork (.done [415,429])
(.done [430,368,148,474,426,381,163])))
(.fork (.fork (.done [16,163])
(.fork (.done [16])
(.done [415,413])))
(.done [450,405,448,22]))))
private theorem test15d4 : verify pool buyer (upper buyer) 15 4 path15d4=true := by decide +kernel
theorem proof15d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15 (2^4) :=
  NativeUpperPathAPI.sound inv fund test15d4
end CollatzConjecture.Profile31FirstForest
