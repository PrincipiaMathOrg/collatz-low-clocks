import Collatz.Community.Ledger.LowerDepthBuyer5Forms
namespace CollatzConjecture.LowerDepthBuyer5Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer5Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d5 : Tree := (.fork (.fork (.fork (.done [192,136,390,278,178,130,288,94,366,273])
(.done [192,50,70,306,199,90,94,366,114,273]))
(.fork (.done [192,162])
(.done [192,162,445,178,130,288,368,354])))
(.fork (.fork (.fork (.done [359,204,156,72,323,87])
(.fork (.done [192,113,369,94,354])
(.done [192,113,369,370,354])))
(.fork (.done [350,250,444,353])
(.done [192,293,250,13,370,354])))
(.done [33,205,358,432,217,239,368,354])))
private theorem test0d5 : verify pool buyer (upper buyer) 0 5 path0d5=true := by decide +kernel
theorem proof0d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^5) :=
  NativeUpperPathAPI.sound inv fund test0d5
private def path16d5 : Tree := (.fork (.fork (.fork (.fork (.done [192,126,278,158,100,94,273])
(.done [192,283,380,138,362,178,262,217,273]))
(.fork (.done [440,53])
(.done [192,136,46,53])))
(.fork (.done [192,126,94,273])
(.done [192,334,415,176,448,379,316,432,217,273])))
(.fork (.fork (.done [192,293,327,424,174])
(.fork (.done [442,445,126,17,4,417,180,40,393])
(.fork (.done [442,268])
(.done [33,155,135,320,11,142,40,393]))))
(.fork (.fork (.done [192,113,354])
(.done [192,162,6]))
(.fork (.fork (.done [192,113,354])
(.done [192,195,403,433,140,354]))
(.fork (.done [424,174,6])
(.done [327]))))))
private theorem test16d5 : verify pool buyer (upper buyer) 16 5 path16d5=true := by decide +kernel
theorem proof16d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16 (2^5) :=
  NativeUpperPathAPI.sound inv fund test16d5
private def path8d4 : Tree := (.fork (.fork (.fork (.fork (.done [192,379,294,409,224,40,393])
(.fork (.done [192,293,351,62,327])
(.done [192,444,268])))
(.done [192,113,96,94,273]))
(.fork (.done [14,184,126,278,428,222,444,268])
(.done [14,184,126,278,178,387,273])))
(.fork (.fork (.done [14,184])
(.done [192,162,269]))
(.done [192,162,352,252,268])))
private theorem test8d4 : verify pool buyer (upper buyer) 8 4 path8d4=true := by decide +kernel
theorem proof8d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8 (2^4) :=
  NativeUpperPathAPI.sound inv fund test8d4
private def path4d3 : Tree := (.done [192])
private theorem test4d3 : verify pool buyer (upper buyer) 4 3 path4d3=true := by decide +kernel
theorem proof4d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^3) :=
  NativeUpperPathAPI.sound inv fund test4d3
private def path2d5 : Tree := (.fork (.fork (.fork (.done [192,268])
(.done []))
(.fork (.done [192,136,120,47,56,126,0,40,393])
(.fork (.done [192,445,379,316,277])
(.done [192,445,379,294,97,277]))))
(.fork (.fork (.fork (.fork (.fork (.fork (.done [192,150,294,409,224,40,393])
(.done [192,195,127,257,100,232,393]))
(.fork (.done [192,188,294,97,354])
(.done [192,113,354])))
(.done [19]))
(.fork (.done [33,2,26,99])
(.done [192,113,354])))
(.done [192,305,336,450,294,97,277]))
(.done [192,293,229])))
private theorem test2d5 : verify pool buyer (upper buyer) 2 5 path2d5=true := by decide +kernel
theorem proof2d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^5) :=
  NativeUpperPathAPI.sound inv fund test2d5
private def path18d7 : Tree := (.fork (.fork (.done [192,445,379,316,354])
(.fork (.done [13,84,91,370,354])
(.fork (.fork (.fork (.done [445,379,316,45,115,273])
(.done [110,247,273]))
(.done [192,113,260,277]))
(.done [192,293,425]))))
(.fork (.done [192,293,351,401,424])
(.done [192,445,251,401,424])))
private theorem test18d7 : verify pool buyer (upper buyer) 18 7 path18d7=true := by decide +kernel
theorem proof18d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18 (2^7) :=
  NativeUpperPathAPI.sound inv fund test18d7
private def path82d7 : Tree := (.fork (.fork (.done [293,351,327,424])
(.fork (.fork (.fork (.fork (.done [368,92,354])
(.fork (.done [94,366,365,273])
(.fork (.done [94,366,273])
(.done [368,168,102,260,277]))))
(.done [329,294,368,119,92,354]))
(.done [116,260,277]))
(.fork (.fork (.done [149,91,354])
(.done [293,302]))
(.fork (.fork (.done [91,354])
(.done [28,354]))
(.fork (.fork (.done [293,351,61,55])
(.done [293,145,301,165]))
(.done [116,260,277]))))))
(.done [14,312,20,295,316,354]))
private theorem test82d7 : verify pool buyer (upper buyer) 82 7 path82d7=true := by decide +kernel
theorem proof82d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 82 (2^7) :=
  NativeUpperPathAPI.sound inv fund test82d7
private def path50d6 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [147,378,444,268])
(.done [33,325,120,47,56,79,170]))
(.done [315,208,125,123]))
(.done [192,268,302]))
(.fork (.fork (.done [297,197,83,160,213,372,40,393])
(.done [404,39,260,277]))
(.fork (.done [302])
(.done [425,326,404,273]))))
(.fork (.done [116,260,277])
(.done [192,293,342,48,399,327,424])))
private theorem test50d6 : verify pool buyer (upper buyer) 50 6 path50d6=true := by decide +kernel
theorem proof50d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 50 (2^6) :=
  NativeUpperPathAPI.sound inv fund test50d6
private def path10d4 : Tree := (.done [192])
private theorem test10d4 : verify pool buyer (upper buyer) 10 4 path10d4=true := by decide +kernel
theorem proof10d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10 (2^4) :=
  NativeUpperPathAPI.sound inv fund test10d4
private def path6d5 : Tree := (.fork (.done [192,425,326,250,379,294,437,224,40,393])
(.done [192]))
private theorem test6d5 : verify pool buyer (upper buyer) 6 5 path6d5=true := by decide +kernel
theorem proof6d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^5) :=
  NativeUpperPathAPI.sound inv fund test6d5
private def path22d7 : Tree := (.fork (.fork (.fork (.fork (.done [192,382,324,295,316,24,31,273])
(.done [192,425,326,286,237,24,31,273]))
(.fork (.done [192,293,265,411,206,229])
(.fork (.done [442,266,240,411,206,229])
(.done [192,293,411,206,229]))))
(.fork (.done [295,316,24,31,273])
(.done [226,66,286,237,24,31,273])))
(.done [192]))
private theorem test22d7 : verify pool buyer (upper buyer) 22 7 path22d7=true := by decide +kernel
theorem proof22d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 22 (2^7) :=
  NativeUpperPathAPI.sound inv fund test22d7
private def path86d8 : Tree := (.fork (.fork (.fork (.done [192,397,395,234,214,288,94,24,31,273])
(.done [192,397,395,234,200,40,393]))
(.done [192]))
(.fork (.fork (.fork (.fork (.done [192,397,76,40,393])
(.fork (.fork (.done [192,388,40,393])
(.done [423,235,99]))
(.done [192,128,411,206,229])))
(.done [192]))
(.done [192,425,400,240,411,206,229]))
(.done [192,397,418,234,214,288,28,45,273])))
private theorem test86d8 : verify pool buyer (upper buyer) 86 8 path86d8=true := by decide +kernel
theorem proof86d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 86 (2^8) :=
  NativeUpperPathAPI.sound inv fund test86d8
end CollatzConjecture.LowerDepthBuyer5Forest

namespace CollatzConjecture.LowerDepthBuyer5Forest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open LowerDepthBuyer5Forms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path214d8 : Tree := (.fork (.done [192])
(.fork (.done [171,312,76,28,24,31,273])
(.fork (.fork (.fork (.done [192,293,229])
(.done [442,410,35,107,229]))
(.done [14,184,338,341,28,277]))
(.fork (.done [192,128,250,140,182,45,273])
(.done [192,128,229])))))
private theorem test214d8 : verify pool buyer (upper buyer) 214 8 path214d8=true := by decide +kernel
theorem proof214d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 214 (2^8) :=
  NativeUpperPathAPI.sound inv fund test214d8
private def path54d6 : Tree := (.fork (.done [192])
(.fork (.fork (.fork (.done [192,290,354])
(.done [192,388,406,127,97,182,45,273]))
(.fork (.fork (.done [192,397,9,368,357,277])
(.done [192,397,9,153,40,393]))
(.done [192,163,412,360,294,94,366,273])))
(.fork (.done [192,388,406,127,28,24,31,45,273])
(.done [192,434,190,90,94,366,273]))))
private theorem test54d6 : verify pool buyer (upper buyer) 54 6 path54d6=true := by decide +kernel
theorem proof54d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 54 (2^6) :=
  NativeUpperPathAPI.sound inv fund test54d6
private def path14d5 : Tree := (.done [192])
private theorem test14d5 : verify pool buyer (upper buyer) 14 5 path14d5=true := by decide +kernel
theorem proof14d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 14 (2^5) :=
  NativeUpperPathAPI.sound inv fund test14d5
private def path30d6 : Tree := (.fork (.fork (.fork (.done [171,173])
(.fork (.fork (.fork (.done [192,269,74])
(.done [192,293]))
(.done [192,254,304,243]))
(.fork (.done [192,293,219,231])
(.done [192,269,74]))))
(.done [192,269,308]))
(.fork (.fork (.done [192,246,256,277])
(.done [192,412,379,202,280,409,224,40,393]))
(.fork (.done [192,116,277])
(.done [192,116,354]))))
private theorem test30d6 : verify pool buyer (upper buyer) 30 6 path30d6=true := by decide +kernel
theorem proof30d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 30 (2^6) :=
  NativeUpperPathAPI.sound inv fund test30d6
private def path62d8 : Tree := (.fork (.fork (.done [192,113,369,94,114,273])
(.fork (.fork (.done [192,290,354])
(.fork (.done [192,128,411,206,229])
(.done [192,425,326,104,229])))
(.fork (.fork (.done [192,293,186,231])
(.fork (.done [192,113,354])
(.done [192,293,94,166,354])))
(.done [171,312,232,40,393]))))
(.fork (.fork (.done [192,293,94,114,273])
(.done [192,293,186,231]))
(.fork (.done [192,113,369,97,277])
(.fork (.done [192,113,369,94,114,273])
(.done [66])))))
private theorem test62d8 : verify pool buyer (upper buyer) 62 8 path62d8=true := by decide +kernel
theorem proof62d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 62 (2^8) :=
  NativeUpperPathAPI.sound inv fund test62d8
private def path190d8 : Tree := (.fork (.done [297,22,298,234,126,0,345,391,94,114,273])
(.fork (.fork (.fork (.done [192,293,368,260,277])
(.fork (.fork (.done [192,293,94,273])
(.done [192,293,80]))
(.done [192,293,244,162])))
(.fork (.done [192,293,28,273])
(.done [192,293,94,273])))
(.fork (.done [192,293,162])
(.done [192,293,94,273]))))
private theorem test190d8 : verify pool buyer (upper buyer) 190 8 path190d8=true := by decide +kernel
theorem proof190d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 190 (2^8) :=
  NativeUpperPathAPI.sound inv fund test190d8
private def path126d7 : Tree := (.fork (.done [192,269,445,379,294,409,224,40,393])
(.fork (.done [192,113,369,284,294,409,224,40,393])
(.done [192,311,427,254,294,409,224,40,393])))
private theorem test126d7 : verify pool buyer (upper buyer) 126 7 path126d7=true := by decide +kernel
theorem proof126d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 126 (2^7) :=
  NativeUpperPathAPI.sound inv fund test126d7
private def path1d3 : Tree := (.fork (.fork (.fork (.done [14,348,421,43,109,316,432,217,29,21,346,156,408,40,393])
(.fork (.fork (.done [192,293,327])
(.done [192,431,244,65,376,314,58]))
(.fork (.done [279,40,393])
(.done [14,348,408,40,393]))))
(.fork (.fork (.done [14,348,421,279,256,258,288,408,40,393])
(.fork (.done [43,109,316,319,210,275,408,40,393])
(.done [192,136,120,47,421,408,40,393])))
(.done [192,316,319,210,275,408,40,393])))
(.fork (.fork (.fork (.done [14,348,88,46,53])
(.done [14,348,420,109,294,333,40,393]))
(.done [21,346,156,439,203,316,432,29,408,40,393]))
(.fork (.done [192,384,444])
(.done [192,384,379,202,438,157,347,20]))))
private theorem test1d3 : verify pool buyer (upper buyer) 1 3 path1d3=true := by decide +kernel
theorem proof1d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^3) :=
  NativeUpperPathAPI.sound inv fund test1d3
private def path5d5 : Tree := (.fork (.fork (.fork (.done [192,305,446])
(.done [279,97,354]))
(.done [279,97,277]))
(.fork (.fork (.done [279,97,277])
(.fork (.done [248,332,408,40,393])
(.fork (.done [293,351,62,34,207,218])
(.done [293,207,218]))))
(.fork (.fork (.done [192,293,229])
(.fork (.done [279,333,40,393])
(.done [252,270,219,206,229])))
(.fork (.done [293,35,218])
(.done [113,331,354])))))
private theorem test5d5 : verify pool buyer (upper buyer) 5 5 path5d5=true := by decide +kernel
theorem proof5d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^5) :=
  NativeUpperPathAPI.sound inv fund test5d5
private def path21d5 : Tree := (.fork (.fork (.fork (.done [293,374,36])
(.fork (.done [133,40,393])
(.fork (.done [133,317,220,69])
(.done [308,352]))))
(.done [279,203,294,332,408,40,393]))
(.done [279,97,277]))
private theorem test21d5 : verify pool buyer (upper buyer) 21 5 path21d5=true := by decide +kernel
theorem proof21d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 21 (2^5) :=
  NativeUpperPathAPI.sound inv fund test21d5
private def path13d4 : Tree := (.done [192,308])
private theorem test13d4 : verify pool buyer (upper buyer) 13 4 path13d4=true := by decide +kernel
theorem proof13d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^4) :=
  NativeUpperPathAPI.sound inv fund test13d4
private def path3d2 : Tree := (.done [192])
private theorem test3d2 : verify pool buyer (upper buyer) 3 2 path3d2=true := by decide +kernel
theorem proof3d2 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^2) :=
  NativeUpperPathAPI.sound inv fund test3d2
end CollatzConjecture.LowerDepthBuyer5Forest
