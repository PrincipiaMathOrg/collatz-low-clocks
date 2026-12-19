import Collatz.Community.Ledger.NativeSecondForms
namespace CollatzConjecture.NativeSecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeSecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path0d3 : Tree := (.done [163,366,222,177,160,328,181,125,232])
private theorem test0d3 : verify pool buyer (upper buyer) 0 3 path0d3=true := by decide +kernel
theorem proof0d3 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 (2^3) :=
  NativeUpperPathAPI.sound inv fund test0d3
private def path4d5 : Tree := (.fork (.fork (.fork (.fork (.done [103,281,411,332,22])
(.done [325,411,332]))
(.fork (.done [103,226,124,123])
(.done [103,226,285,349,251,15,123])))
(.fork (.fork (.fork (.done [163,353,25])
(.done [163,366,222,177,172,33,409,395,245]))
(.fork (.done [103,285,183])
(.done [103,356,45,403,183])))
(.done [163,366,222,177,172,33,409,395,183])))
(.done [92,151,23,160,217]))
private theorem test4d5 : verify pool buyer (upper buyer) 4 5 path4d5=true := by decide +kernel
theorem proof4d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 4 (2^5) :=
  NativeUpperPathAPI.sound inv fund test4d5
private def path20d8 : Tree := (.fork (.done [92,236,375])
(.done [92,151,201,159]))
private theorem test20d8 : verify pool buyer (upper buyer) 20 8 path20d8=true := by decide +kernel
theorem proof20d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 20 (2^8) :=
  NativeUpperPathAPI.sound inv fund test20d8
private def path148d9 : Tree := (.fork (.fork (.done [92,151,23])
(.done [103,306,285]))
(.fork (.fork (.fork (.done [286,256,285])
(.done [92,151,23]))
(.fork (.fork (.done [92,143,297])
(.done [92,151,23]))
(.fork (.fork (.done [92,151,79,13,123])
(.fork (.fork (.done [286,411,82,9])
(.done [285,174,48,9]))
(.fork (.done [92,166,55])
(.done [92,151,23]))))
(.fork (.done [92,151,23])
(.done [163,213,285])))))
(.fork (.done [92,325,285])
(.done [92,151,23]))))
private theorem test148d9 : verify pool buyer (upper buyer) 148 9 path148d9=true := by decide +kernel
theorem proof148d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 148 (2^9) :=
  NativeUpperPathAPI.sound inv fund test148d9
private def path404d9 : Tree := (.fork (.done [92,35,215])
(.done [92,151,23]))
private theorem test404d9 : verify pool buyer (upper buyer) 404 9 path404d9=true := by decide +kernel
theorem proof404d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 404 (2^9) :=
  NativeUpperPathAPI.sound inv fund test404d9
private def path84d7 : Tree := (.fork (.done [163,366,222,177,160,217,278,58,265,47])
(.done [163,366,222,177]))
private theorem test84d7 : verify pool buyer (upper buyer) 84 7 path84d7=true := by decide +kernel
theorem proof84d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 84 (2^7) :=
  NativeUpperPathAPI.sound inv fund test84d7
private def path52d6 : Tree := (.fork (.fork (.fork (.done [92,356])
(.fork (.done [92,151])
(.done [92,186,258])))
(.done [103,306,143,295,43,297]))
(.done [163,366,222,177]))
private theorem test52d6 : verify pool buyer (upper buyer) 52 6 path52d6=true := by decide +kernel
theorem proof52d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 52 (2^6) :=
  NativeUpperPathAPI.sound inv fund test52d6
private def path12d4 : Tree := (.fork (.fork (.done [163,366,222,177,285,224,183])
(.done [92,325,160,224,183]))
(.fork (.fork (.done [92,325,285,183])
(.done [92,236,375,160,183]))
(.fork (.fork (.fork (.done [92,325,160,183])
(.done [92,325,285,183]))
(.fork (.fork (.done [92,325,404,327,183])
(.done [92,151,256,285,183]))
(.done [92,236,375,160,101,65,169])))
(.fork (.done [92,236,375,160,183])
(.done [92,236,375,285,183])))))
private theorem test12d4 : verify pool buyer (upper buyer) 12 4 path12d4=true := by decide +kernel
theorem proof12d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 12 (2^4) :=
  NativeUpperPathAPI.sound inv fund test12d4
private def path2d2 : Tree := (.fork (.fork (.done [163,366,222,177,160,224,183,232])
(.done [163,366,222,382,6,317,81,224,183,232]))
(.fork (.done [163,300,384,224,183,232])
(.fork (.fork (.fork (.fork (.done [103,325,126,130,411,164])
(.fork (.done [103,325,404,327,61,183])
(.done [103,151,226,54,145,377])))
(.done [103,151,226,23,333,82]))
(.done [163,366,222,177,381,363,224,183]))
(.fork (.fork (.done [163,366,222,177,160,285,224,183])
(.fork (.fork (.done [103,256,255,411,164,253])
(.done [163,152,371,411,82,253]))
(.fork (.done [103,151,226,23])
(.done [103,236,229,159]))))
(.done [163,366,222,177,333,82])))))
private theorem test2d2 : verify pool buyer (upper buyer) 2 2 path2d2=true := by decide +kernel
theorem proof2d2 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 2 (2^2) :=
  NativeUpperPathAPI.sound inv fund test2d2
private def path1d8 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [163,371,349,245,203])
(.done [314,397,124,328,123]))
(.fork (.done [248,350,349,170,246,203])
(.done [163,366,222,319,203])))
(.done [248,411,41,203]))
(.done [248,350,349,245,37,203]))
(.done [163,366,222,101,224,183]))
private theorem test1d8 : verify pool buyer (upper buyer) 1 8 path1d8=true := by decide +kernel
theorem proof1d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 1 (2^8) :=
  NativeUpperPathAPI.sound inv fund test1d8
private def path129d8 : Tree := (.fork (.done [163,138,150,411,41,203])
(.fork (.fork (.fork (.fork (.fork (.done [92,263,147,207,87,189,10,79,364,320])
(.done [92,390,362,37,203]))
(.done [248,350,80,10,79,364,37,203]))
(.fork (.done [248,350,362,4,109,224,183])
(.done [92,390,349,170,246,203])))
(.done [163,366,222,101,224,183]))
(.fork (.fork (.done [248,411,252,409,41,203])
(.done [163,366,222,101,224,183]))
(.fork (.done [248,411,332])
(.fork (.done [163,300,384,224,183])
(.done [163,366,222,192,384,224,116]))))))
private theorem test129d8 : verify pool buyer (upper buyer) 129 8 path129d8=true := by decide +kernel
theorem proof129d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 129 (2^8) :=
  NativeUpperPathAPI.sound inv fund test129d8
private def path65d8 : Tree := (.fork (.fork (.fork (.done [103,230,23,160])
(.fork (.fork (.done [92,23,157,118])
(.done [92,23,157,266,99,360,221,41,203]))
(.done [248,68,107,292,67,270])))
(.done [248,411,332,160,203]))
(.fork (.fork (.done [248,350,312,344,66,90])
(.done [163,274,313,349,203]))
(.fork (.done [248,411,56,203])
(.done [248,411,41,203]))))
private theorem test65d8 : verify pool buyer (upper buyer) 65 8 path65d8=true := by decide +kernel
theorem proof65d8 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 65 (2^8) :=
  NativeUpperPathAPI.sound inv fund test65d8
private def path193d9 : Tree := (.fork (.fork (.fork (.done [163,138,413,72,147,19,99,221,41,203])
(.done [163,138,150,303,107,191,120,239,123]))
(.fork (.done [163,138,281,211,336,209])
(.fork (.fork (.done [163,138,413,271,309])
(.done [163,138,283,44,355,184,41,203]))
(.done [163,138,150,411,82,203]))))
(.fork (.fork (.done [163,138,411,332,160,253,56,203])
(.fork (.done [314,204,284,355,203])
(.fork (.fork (.done [163,154,203])
(.done [314,204,128,343,61,183]))
(.done [347,84,141,218,111]))))
(.done [163,366,222,29,109,224,183])))
private theorem test193d9 : verify pool buyer (upper buyer) 193 9 path193d9=true := by decide +kernel
theorem proof193d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 193 (2^9) :=
  NativeUpperPathAPI.sound inv fund test193d9
end CollatzConjecture.NativeSecondForest

namespace CollatzConjecture.NativeSecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeSecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
private def path449d9 : Tree := (.fork (.fork (.fork (.done [163,138,150,340,52])
(.done [103,76,256]))
(.fork (.done [163,138,340,52,203])
(.done [248,350,349,217,252,203])))
(.fork (.done [248,350,128,343,245,61,183])
(.fork (.fork (.done [314,355,203])
(.fork (.done [314,397,156,203])
(.fork (.done [103,23,386,253,203])
(.done [347,256,255,67]))))
(.fork (.done [103,94,323,23,203])
(.done [163,138,303,71,362,206,221,41,203])))))
private theorem test449d9 : verify pool buyer (upper buyer) 449 9 path449d9=true := by decide +kernel
theorem proof449d9 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 449 (2^9) :=
  NativeUpperPathAPI.sound inv fund test449d9
private def path33d6 : Tree := (.fork (.fork (.fork (.fork (.done [92,236,375,160,217,128,245,203])
(.fork (.done [411,332,381,123])
(.done [163,392,284,124,123])))
(.done [163,274,256,255,25]))
(.fork (.fork (.done [163,274,368,255,25])
(.done [92,236,299,157,124,120,239,123]))
(.fork (.fork (.done [92,350,204,134,310,273,292,0,75,25])
(.done [92,236,299]))
(.done [92,411,164,409,41,203]))))
(.fork (.fork (.done [103,411,332,160,183])
(.done [103,194,256]))
(.fork (.done [103,186,313,204,25])
(.fork (.done [103,340,359])
(.done [103,186,256])))))
private theorem test33d6 : verify pool buyer (upper buyer) 33 6 path33d6=true := by decide +kernel
theorem proof33d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 33 (2^6) :=
  NativeUpperPathAPI.sound inv fund test33d6
private def path17d5 : Tree := (.done [163,274,411,332,157,285])
private theorem test17d5 : verify pool buyer (upper buyer) 17 5 path17d5=true := by decide +kernel
theorem proof17d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 17 (2^5) :=
  NativeUpperPathAPI.sound inv fund test17d5
private def path9d5 : Tree := (.fork (.done [163,366,222,177,157,285,349,245,61,183])
(.fork (.done [92,350,105,285])
(.fork (.fork (.fork (.fork (.done [92,324,124,269,41,203])
(.done [92,324,407,203]))
(.fork (.done [92,324,407])
(.done [92,324,411,164,253,41,203])))
(.done [276,411,82,203]))
(.done [163,300,384,224,183]))))
private theorem test9d5 : verify pool buyer (upper buyer) 9 5 path9d5=true := by decide +kernel
theorem proof9d5 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 9 (2^5) :=
  NativeUpperPathAPI.sound inv fund test9d5
private def path25d7 : Tree := (.fork (.fork (.fork (.fork (.fork (.done [276,156,203])
(.fork (.done [276,90])
(.done [276,378,178])))
(.done [92,411,335,409,41,203]))
(.done [163,366,222,192,21,114]))
(.fork (.done [163,138,38,373,203])
(.done [92,411,335,409,41,203])))
(.fork (.done [163,366,222,192,21,114])
(.done [163,274,411,335,203])))
private theorem test25d7 : verify pool buyer (upper buyer) 25 7 path25d7=true := by decide +kernel
theorem proof25d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 25 (2^7) :=
  NativeUpperPathAPI.sound inv fund test25d7
private def path89d7 : Tree := (.fork (.fork (.fork (.fork (.done [324,256,242,114])
(.fork (.done [324,156,252])
(.done [324,411,164,170,319,88,252])))
(.done [276,156,160,203]))
(.fork (.fork (.done [163,300,137,160,203])
(.done [324,411,82,33]))
(.fork (.fork (.done [324,411,82,33])
(.done [324,156,160,203]))
(.fork (.done [324,156,136,101,224,183])
(.done [324,407,149,37,203])))))
(.fork (.fork (.done [324,285,80,305])
(.fork (.done [289,411,164,409,41])
(.fork (.fork (.done [289,124,26,123])
(.done [289,256,218]))
(.done [289,124,86,206,221,41]))))
(.done [324,236,375,160,203])))
private theorem test89d7 : verify pool buyer (upper buyer) 89 7 path89d7=true := by decide +kernel
theorem proof89d7 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 89 (2^7) :=
  NativeUpperPathAPI.sound inv fund test89d7
private def path57d6 : Tree := (.done [163,366,222,192,243])
private theorem test57d6 : verify pool buyer (upper buyer) 57 6 path57d6=true := by decide +kernel
theorem proof57d6 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 57 (2^6) :=
  NativeUpperPathAPI.sound inv fund test57d6
private def path5d4 : Tree := (.fork (.done [163,366,222,177,160,348,244,183])
(.fork (.done [163,331,371,240,151])
(.done [163,366,222,177,333,410,236,229,143,62,290,197])))
private theorem test5d4 : verify pool buyer (upper buyer) 5 4 path5d4=true := by decide +kernel
theorem proof5d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 5 (2^4) :=
  NativeUpperPathAPI.sound inv fund test5d4
private def path13d4 : Tree := (.fork (.fork (.done [163,274,262,285,244,183])
(.fork (.done [400,399,325,285,203])
(.done [163,366,222,101,183])))
(.fork (.fork (.fork (.fork (.done [96,113,285,244,183])
(.fork (.done [163,366,222,177,22,203])
(.fork (.fork (.fork (.done [103,17,23,172,261,33,253,235,56,318,37])
(.done [199,285,244,50,224,183]))
(.fork (.done [103,31,350,67])
(.done [163,366,222])))
(.fork (.done [103,350,67])
(.fork (.done [163,152,285,388,132,2])
(.done [163,152,285,156,235,41]))))))
(.done [163,338,124,269,203]))
(.done [276,262,285]))
(.done [163,366,222,177,160,348,203])))
private theorem test13d4 : verify pool buyer (upper buyer) 13 4 path13d4=true := by decide +kernel
theorem proof13d4 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 13 (2^4) :=
  NativeUpperPathAPI.sound inv fund test13d4
private def path3d2 : Tree := (.fork (.done [163,366,222,177,202])
(.done [163,366,222,177,160,328,181,125,232]))
private theorem test3d2 : verify pool buyer (upper buyer) 3 2 path3d2=true := by decide +kernel
theorem proof3d2 {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 3 (2^2) :=
  NativeUpperPathAPI.sound inv fund test3d2
end CollatzConjecture.NativeSecondForest

namespace CollatzConjecture.NativeSecondForest
open NativeUpperPathAPI (Tree Wallet Form value upper verify)
open NativeSecondForms (buyer pool)
open Row314BinaryJoin (Result)
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048
theorem all {P H : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (fund : ∀ x,H x→Wallet pool P x) :
    Result H (fun z=>P (value buyer z)) (fun z=>P (value (upper buyer) z)) 0 1 :=
  (Row314BinaryJoin.fork (r:=0) (p:=1) (Row314BinaryJoin.fork (r:=0) (p:=2) (Row314BinaryJoin.fork (r:=0) (p:=4) (proof0d3 inv fund) (Row314BinaryJoin.fork (r:=4) (p:=8) (Row314BinaryJoin.fork (r:=4) (p:=16) (proof4d5 inv fund) (Row314BinaryJoin.fork (r:=20) (p:=32) (Row314BinaryJoin.fork (r:=20) (p:=64) (Row314BinaryJoin.fork (r:=20) (p:=128) (proof20d8 inv fund) (Row314BinaryJoin.fork (r:=148) (p:=256) (proof148d9 inv fund) (proof404d9 inv fund))) (proof84d7 inv fund)) (proof52d6 inv fund))) (proof12d4 inv fund))) (proof2d2 inv fund)) (Row314BinaryJoin.fork (r:=1) (p:=2) (Row314BinaryJoin.fork (r:=1) (p:=4) (Row314BinaryJoin.fork (r:=1) (p:=8) (Row314BinaryJoin.fork (r:=1) (p:=16) (Row314BinaryJoin.fork (r:=1) (p:=32) (Row314BinaryJoin.fork (r:=1) (p:=64) (Row314BinaryJoin.fork (r:=1) (p:=128) (proof1d8 inv fund) (proof129d8 inv fund)) (Row314BinaryJoin.fork (r:=65) (p:=128) (proof65d8 inv fund) (Row314BinaryJoin.fork (r:=193) (p:=256) (proof193d9 inv fund) (proof449d9 inv fund)))) (proof33d6 inv fund)) (proof17d5 inv fund)) (Row314BinaryJoin.fork (r:=9) (p:=16) (proof9d5 inv fund) (Row314BinaryJoin.fork (r:=25) (p:=32) (Row314BinaryJoin.fork (r:=25) (p:=64) (proof25d7 inv fund) (proof89d7 inv fund)) (proof57d6 inv fund)))) (Row314BinaryJoin.fork (r:=5) (p:=8) (proof5d4 inv fund) (proof13d4 inv fund))) (proof3d2 inv fund)))
#print axioms all
end CollatzConjecture.NativeSecondForest
