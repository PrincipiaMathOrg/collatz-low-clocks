import Collatz.Community.Ledger.Profile571FirstForms
namespace CollatzConjecture.Profile571FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d5 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [181,474,256,342])
(.done [354,64]))
(.fork (.done [414,332,134,87,175,147])
(.done [414,332,134,186,374,344,314,349,147])))
(.fork (.done [414,332,134,87,175,147])
(.fork (.done [414,332,134,531,456,175,147])
(.done [354,64,412]))))
(.done [217,176,503,141]))
(.fork (.fork (.done [217,176,503,141])
(.done [414,332,134,476,402,391,409,175,147]))
(.fork (.fork (.done [414,332,134,503,141])
(.done [217,176,476,402,225,367,511,390,349,147]))
(.fork (.fork (.done [345,375,222,390,349,147])
(.done [414,332,134,90,287,556,121,196,112,411,35,147]))
(.done [217,311,72,268,147])))))
private theorem test0d5 : verify pool buyer (upper buyer) 0 5 path0d5=true := by decide +kernel
theorem proof0d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^5) :=
  NativeUpperPathAPI.sound inv fund test0d5
private def path16d5 : Tree := (.fork (.fork (.done [83,449,382,127,417,189,254,498,157,9,420,419,511,175,147])
(.fork (.done [414,332,134,503])
(.fork (.done [83,449,382,334,391,483])
(.done [414,332,134,293,15,59]))))
(.fork (.fork (.done [434,536,436,145,409,175,147])
(.done [83,449,55,494,99,409,175,147]))
(.done [217,176,470,556,121,409,175,147])))
private theorem test16d5 : verify pool buyer (upper buyer) 16 5 path16d5=true := by decide +kernel
theorem proof16d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 16 (2^5) :=
  NativeUpperPathAPI.sound inv fund test16d5
private def path8d6 : Tree := (.fork (.fork (.done [414,332,134,45,299,505,215])
(.fork (.fork (.done [202,467,29,339,432,13,35,329,170])
(.done [354,130,70,220]))
(.done [354,48,220])))
(.fork (.done [414,332,134,87,315,360,359,13,35,329,170])
(.fork (.fork (.done [7,252,87,315,345,464,241])
(.done [491,488,160,468]))
(.done [491,488,436,145,147]))))
private theorem test8d6 : verify pool buyer (upper buyer) 8 6 path8d6=true := by decide +kernel
theorem proof8d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 8 (2^6) :=
  NativeUpperPathAPI.sound inv fund test8d6
private def path40d6 : Tree := (.fork (.fork (.fork (.done [179,476,402,513,205])
(.done [179,87,526,368,147]))
(.fork (.done [202,167,270,150,227,173,329,170])
(.fork (.done [354,347,35,329,170])
(.done [202,167,270,13,329,170]))))
(.fork (.fork (.fork (.done [181,31,284,211,511,205])
(.done [354,220]))
(.fork (.fork (.done [181,66,419,511,205])
(.done [181,208,545,511,454,63,524,235]))
(.done [181,382,450,231,506])))
(.done [5,252,476,402,513,205])))
private theorem test40d6 : verify pool buyer (upper buyer) 40 6 path40d6=true := by decide +kernel
theorem proof40d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 40 (2^6) :=
  NativeUpperPathAPI.sound inv fund test40d6
private def path24d5 : Tree := (.fork (.done [217,176,503])
(.fork (.fork (.done [272,36,201,396])
(.fork (.done [217,176,476,402])
(.fork (.done [217,176,87,315,396,214,220])
(.done [217,150,32,21,147]))))
(.done [217,176,478,305,511,520,259,349,147])))
private theorem test24d5 : verify pool buyer (upper buyer) 24 5 path24d5=true := by decide +kernel
theorem proof24d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 24 (2^5) :=
  NativeUpperPathAPI.sound inv fund test24d5
private def path4d4 : Tree := (.fork (.fork (.fork (.fork (.done [128,334,90,287])
(.done [128,296,441,362,189,254,90,287]))
(.fork (.fork (.done [515,541,147])
(.done [128,296,441,75,334,90,287,147]))
(.done [381,528,551,423,510,147])))
(.done [381,476,402,90,287,147]))
(.fork (.fork (.done [381,531,309])
(.fork (.done [381,531,205])
(.fork (.done [381,503,147])
(.done [217,176,432,242,150,93,395]))))
(.fork (.fork (.fork (.done [6,207,538,153])
(.done [6,468]))
(.done [381,531,309]))
(.fork (.fork (.done [381,531,309])
(.done [414,25,400,301,447]))
(.done [381,87,526,46,349,147])))))
private theorem test4d4 : verify pool buyer (upper buyer) 4 4 path4d4=true := by decide +kernel
theorem proof4d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^4) :=
  NativeUpperPathAPI.sound inv fund test4d4
private def path12d4 : Tree := (.fork (.fork (.done [6,275,341,503,141])
(.done [503,141]))
(.fork (.fork (.fork (.done [476,402,367,147])
(.done [493,38,13,510,147]))
(.done [515,541,294,96,517,425,16,428,147]))
(.done [354])))
private theorem test12d4 : verify pool buyer (upper buyer) 12 4 path12d4=true := by decide +kernel
theorem proof12d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^4) :=
  NativeUpperPathAPI.sound inv fund test12d4
private def path2d5 : Tree := (.fork (.fork (.done [181,452,267,426,9,420,419,147])
(.done [217,372,204,147]))
(.fork (.fork (.fork (.done [6])
(.done [236,251,377,548,349,147]))
(.done [414,134,513,149,501,111,147]))
(.fork (.fork (.done [198,485,560,242,432,293,26,346,204,147])
(.done [6,367,147]))
(.done [217,372,204,147]))))
private theorem test2d5 : verify pool buyer (upper buyer) 2 5 path2d5=true := by decide +kernel
theorem proof2d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^5) :=
  NativeUpperPathAPI.sound inv fund test2d5
private def path18d5 : Tree := (.fork (.fork (.fork (.done [384,9,420,419,147])
(.done [132,473,345]))
(.done [6]))
(.fork (.fork (.fork (.done [384,365])
(.done [85,278,57,528,406,147]))
(.done [104,102,186,462,261,322]))
(.fork (.done [181,365])
(.fork (.done [104,102,372,532,347,27,292])
(.done [57,87,315,396,204,147])))))
private theorem test18d5 : verify pool buyer (upper buyer) 18 5 path18d5=true := by decide +kernel
theorem proof18d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 18 (2^5) :=
  NativeUpperPathAPI.sound inv fund test18d5
private def path10d4 : Tree := (.fork (.fork (.fork (.done [181,419,147])
(.done [181,438,496,244,545,147]))
(.fork (.done [476,402,204,147])
(.done [181,438,496,162,136,41,154,126,450,218,244,545,147])))
(.fork (.done [476,402,204,147])
(.fork (.fork (.fork (.done [87,258,391,409,42,159,423,109,406,147])
(.done [476,402,13,336,291,277,77]))
(.done [87,109,406,147]))
(.fork (.done [282,485,560,319,242,316,13,277,77])
(.fork (.done [87,109,406,147])
(.done [181,419,393,169]))))))
private theorem test10d4 : verify pool buyer (upper buyer) 10 4 path10d4=true := by decide +kernel
theorem proof10d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 10 (2^4) :=
  NativeUpperPathAPI.sound inv fund test10d4
private def path6d3 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [87,526,368,147])
(.done [476,402,147]))
(.done [531,289,3,395,12]))
(.fork (.done [217,176,325,462,261,115,322,534,142])
(.fork (.fork (.fork (.done [87,367])
(.done [217,176,558]))
(.done [491,488,555,483,12]))
(.done [87,280,147]))))
(.done [515,541]))
(.fork (.fork (.done [414,332,134])
(.done [6,489,490,87,510,147]))
(.fork (.fork (.done [414,332,134,540,514,6,489,490,87,510,147])
(.done [414,332,134]))
(.done [217,380,6,489,490,476,402,367,147]))))
private theorem test6d3 : verify pool buyer (upper buyer) 6 3 path6d3=true := by decide +kernel
theorem proof6d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 6 (2^3) :=
  NativeUpperPathAPI.sound inv fund test6d3
end CollatzConjecture.Profile571FirstForest

namespace CollatzConjecture.Profile571FirstForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open Profile571FirstForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path1d2 : Tree := (.fork (.done [414,332,134])
(.fork (.fork (.fork (.fork (.done [7,515,541,125,388,257,88,303,244,545,147])
(.done [56,10,232,377,345,228,23,116,462,261]))
(.done [414,134,399,515,541,125,388,390,225,367,147]))
(.fork (.fork (.done [181,321,244,545])
(.done [493,38,225,367]))
(.done [414,332,134,476,402,106,225,367,147])))
(.fork (.fork (.fork (.done [414,332,134,491,488,469,263,101,342,419,147])
(.done [183,486,330,515,541,498,265,61,519,211,147]))
(.fork (.done [414,134,7,377,314,510,147])
(.done [78,52,376,381,443,405,106,510,147])))
(.done [414,332,134,7,10,232,377,314,480,523,510,147]))))
private theorem test1d2 : verify pool buyer (upper buyer) 1 2 path1d2=true := by decide +kernel
theorem proof1d2 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^2) :=
  NativeUpperPathAPI.sound inv fund test1d2
private def path3d4 : Tree := (.fork (.done [381,444,95,548,349,147])
(.fork (.done [515,541,147])
(.fork (.fork (.done [181,327,246,9,420,419])
(.done [515,541,335,543,475,256,342,9,420,419]))
(.done [515,541]))))
private theorem test3d4 : verify pool buyer (upper buyer) 3 4 path3d4=true := by decide +kernel
theorem proof3d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^4) :=
  NativeUpperPathAPI.sound inv fund test3d4
private def path11d4 : Tree := (.fork (.fork (.done [6,312,341,548,349,147])
(.fork (.fork (.done [6,312,341,356,230])
(.done [6,398,372]))
(.fork (.fork (.done [176,123,87,139,351,147])
(.done [176,123,476,402,191,406,147]))
(.fork (.done [6,312,341,372])
(.done [6,356,230])))))
(.fork (.fork (.fork (.done [381,444,95,372,413])
(.done [381,444,95,548,349,147]))
(.fork (.fork (.done [384,211,200,356,230])
(.done [381,444,95,356,230]))
(.done [414,332,134,176,356,230])))
(.fork (.fork (.done [6,147])
(.done [6,51,378,312,341,511,213,349,147]))
(.done [69,509,314,86,548,349,147]))))
private theorem test11d4 : verify pool buyer (upper buyer) 11 4 path11d4=true := by decide +kernel
theorem proof11d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 11 (2^4) :=
  NativeUpperPathAPI.sound inv fund test11d4
private def path7d4 : Tree := (.done [414,332,134,548,349,147])
private theorem test7d4 : verify pool buyer (upper buyer) 7 4 path7d4=true := by decide +kernel
theorem proof7d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 7 (2^4) :=
  NativeUpperPathAPI.sound inv fund test7d4
private def path15d5 : Tree := (.fork (.fork (.fork (.done [414,332,134,476,402,191,352,406,147])
(.fork (.done [384,211,462,461])
(.done [384,211,255,188])))
(.fork (.done [384,211,511,184,175,147])
(.done [381,511,454,63,165,371,553,550,406,147])))
(.fork (.fork (.fork (.done [6,194,309,76,276,12])
(.done [515,541,458,483,76,276,12]))
(.done [6,87,139,454,63,175,147]))
(.fork (.fork (.done [6,87,139,368,147])
(.fork (.done [6,476,402,191,550,370,406,147])
(.done [6,476,402,191,193,248,306,147])))
(.done [515,541,431,80]))))
private theorem test15d5 : verify pool buyer (upper buyer) 15 5 path15d5=true := by decide +kernel
theorem proof15d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 15 (2^5) :=
  NativeUpperPathAPI.sound inv fund test15d5
private def path31d5 : Tree := (.fork (.fork (.done [414,332,134,87,510])
(.fork (.done [6,255,188,100,262,389,119,387,19,547])
(.done [314,86,476,402,388])))
(.fork (.done [384,1,239,547])
(.done [384,211])))
private theorem test31d5 : verify pool buyer (upper buyer) 31 5 path31d5=true := by decide +kernel
theorem proof31d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 31 (2^5) :=
  NativeUpperPathAPI.sound inv fund test31d5
end CollatzConjecture.Profile571FirstForest
