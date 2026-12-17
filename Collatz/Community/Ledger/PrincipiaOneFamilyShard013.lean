import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l01248 {P : Nat → Prop} (L : Laws P) : AtRow P 118470 124416 :=
  makeRow L 118470 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨288536,0⟩ ⟨287866,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01249 {P : Nat → Prop} (L : Laws P) : AtRow P 102918 124416 :=
  makeRow L 102918 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨329713,0⟩ ⟨269434,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01250 {P : Nat → Prop} (L : Laws P) : AtRow P 40710 124416 :=
  makeRow L 40710 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨97817,0⟩ ⟨195706,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01251 {P : Nat → Prop} (L : Laws P) : AtRow P 17670 124416 :=
  makeRow L 17670 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨51008,0⟩ ⟨505197,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01252 {P : Nat → Prop} (L : Laws P) : AtRow P 79878 124416 :=
  makeRow L 79878 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨161938,0⟩ ⟨726381,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01253 {P : Nat → Prop} (L : Laws P) : AtRow P 64326 124416 :=
  makeRow L 64326 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨133993,0⟩ ⟨671085,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01254 {P : Nat → Prop} (L : Laws P) : AtRow P 95430 124416 :=
  makeRow L 95430 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨343940,0⟩ ⟨781677,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01255 {P : Nat → Prop} (L : Laws P) : AtRow P 33222 124416 :=
  makeRow L 33222 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨121372,0⟩ ⟨560493,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01256 {P : Nat → Prop} (L : Laws P) : AtRow P 9894 124416 :=
  makeRow L 9894 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨22568,0⟩ ⟨477549,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01257 {P : Nat → Prop} (L : Laws P) : AtRow P 72102 124416 :=
  makeRow L 72102 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨173243,0⟩ ⟨698733,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01258 {P : Nat → Prop} (L : Laws P) : AtRow P 103206 124416 :=
  makeRow L 103206 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨282781,0⟩ ⟨809325,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01259 {P : Nat → Prop} (L : Laws P) : AtRow P 66342 124416 :=
  makeRow L 66342 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨255334,0⟩ ⟨339127,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01260 {P : Nat → Prop} (L : Laws P) : AtRow P 97446 124416 :=
  makeRow L 97446 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨296330,0⟩ ⟨394423,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01261 {P : Nat → Prop} (L : Laws P) : AtRow P 35238 124416 :=
  makeRow L 35238 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨120556,0⟩ ⟨283831,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01262 {P : Nat → Prop} (L : Laws P) : AtRow P 43014 124416 :=
  makeRow L 43014 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨147157,0⟩ ⟨297655,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01263 {P : Nat → Prop} (L : Laws P) : AtRow P 105222 124416 :=
  makeRow L 105222 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨379231,0⟩ ⟨408247,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01264 {P : Nat → Prop} (L : Laws P) : AtRow P 27462 124416 :=
  makeRow L 27462 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨93953,0⟩ ⟨270007,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01265 {P : Nat → Prop} (L : Laws P) : AtRow P 101334 124416 :=
  makeRow L 101334 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨346673,0⟩ ⟨401335,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01266 {P : Nat → Prop} (L : Laws P) : AtRow P 39126 124416 :=
  makeRow L 39126 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨118984,0⟩ ⟨290743,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01267 {P : Nat → Prop} (L : Laws P) : AtRow P 85782 124416 :=
  makeRow L 85782 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨274816,0⟩ ⟨373687,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01268 {P : Nat → Prop} (L : Laws P) : AtRow P 23574 124416 :=
  makeRow L 23574 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨63725,0⟩ ⟨263095,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01269 {P : Nat → Prop} (L : Laws P) : AtRow P 116886 124416 :=
  makeRow L 116886 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨280846,0⟩ ⟨428983,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01270 {P : Nat → Prop} (L : Laws P) : AtRow P 83478 124416 :=
  makeRow L 83478 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨190391,0⟩ ⟨246394,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01271 {P : Nat → Prop} (L : Laws P) : AtRow P 21270 124416 :=
  makeRow L 21270 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨76663,0⟩ ⟨172666,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01272 {P : Nat → Prop} (L : Laws P) : AtRow P 10902 124416 :=
  makeRow L 10902 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨39296,0⟩ ⟨456701,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01273 {P : Nat → Prop} (L : Laws P) : AtRow P 52374 124416 :=
  makeRow L 52374 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨134384,0⟩ ⟨209530,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01274 {P : Nat → Prop} (L : Laws P) : AtRow P 97302 124416 :=
  makeRow L 97302 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨350687,0⟩ ⟨420919,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01275 {P : Nat → Prop} (L : Laws P) : AtRow P 35094 124416 :=
  makeRow L 35094 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨80042,0⟩ ⟨302821,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01276 {P : Nat → Prop} (L : Laws P) : AtRow P 57558 124416 :=
  makeRow L 57558 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨221528,0⟩ ⟨690935,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01277 {P : Nat → Prop} (L : Laws P) : AtRow P 99030 124416 :=
  makeRow L 99030 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨211505,0⟩ ⟨264826,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01278 {P : Nat → Prop} (L : Laws P) : AtRow P 36822 124416 :=
  makeRow L 36822 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨125975,0⟩ ⟨191098,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01279 {P : Nat → Prop} (L : Laws P) : AtRow P 119766 124416 :=
  makeRow L 119766 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨259282,0⟩ ⟨927131,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01280 {P : Nat → Prop} (L : Laws P) : AtRow P 43158 124416 :=
  makeRow L 43158 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨103699,0⟩ ⟨282783,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01281 {P : Nat → Prop} (L : Laws P) : AtRow P 29334 124416 :=
  makeRow L 29334 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H]
    ⟨70484,0⟩ ⟨518909,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01282 {P : Nat → Prop} (L : Laws P) : AtRow P 60438 124416 :=
  makeRow L 60438 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H]
    ⟨143564,0⟩ ⟨623885,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01283 {P : Nat → Prop} (L : Laws P) : AtRow P 122646 124416 :=
  makeRow L 122646 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H]
    ⟨392914,0⟩ ⟨833837,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01284 {P : Nat → Prop} (L : Laws P) : AtRow P 13782 124416 :=
  makeRow L 13782 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H]
    ⟨44156,0⟩ ⟨466421,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01285 {P : Nat → Prop} (L : Laws P) : AtRow P 89814 124416 :=
  makeRow L 89814 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨191822,0⟩ ⟨361515,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01286 {P : Nat → Prop} (L : Laws P) : AtRow P 27606 124416 :=
  makeRow L 27606 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨95735,0⟩ ⟨256539,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01287 {P : Nat → Prop} (L : Laws P) : AtRow P 87318 124416 :=
  makeRow L 87318 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨314704,0⟩ ⟨401965,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01288 {P : Nat → Prop} (L : Laws P) : AtRow P 25110 124416 :=
  makeRow L 25110 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨85907,0⟩ ⟨283867,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01289 {P : Nat → Prop} (L : Laws P) : AtRow P 118422 124416 :=
  makeRow L 118422 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨379382,0⟩ ⟨431713,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01290 {P : Nat → Prop} (L : Laws P) : AtRow P 90774 124416 :=
  makeRow L 90774 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨327160,0⟩ ⟨726269,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01291 {P : Nat → Prop} (L : Laws P) : AtRow P 102870 124416 :=
  makeRow L 102870 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨351928,0⟩ ⟨404065,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01292 {P : Nat → Prop} (L : Laws P) : AtRow P 40662 124416 :=
  makeRow L 40662 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨86846,0⟩ ⟨293473,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01293 {P : Nat → Prop} (L : Laws P) : AtRow P 67878 124416 :=
  makeRow L 67878 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨163094,0⟩ ⟨730119,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01294 {P : Nat → Prop} (L : Laws P) : AtRow P 98982 124416 :=
  makeRow L 98982 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨301001,0⟩ ⟨848217,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01295 {P : Nat → Prop} (L : Laws P) : AtRow P 36774 124416 :=
  makeRow L 36774 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨88360,0⟩ ⟨612021,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01296 {P : Nat → Prop} (L : Laws P) : AtRow P 81702 124416 :=
  makeRow L 81702 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨196309,0⟩ ⟨244289,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01297 {P : Nat → Prop} (L : Laws P) : AtRow P 100134 124416 :=
  makeRow L 100134 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨325172,0⟩ ⟨532269,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01298 {P : Nat → Prop} (L : Laws P) : AtRow P 86526 124416 :=
  makeRow L 86526 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨177809,0⟩ ⟨500013,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01299 {P : Nat → Prop} (L : Laws P) : AtRow P 24318 124416 :=
  makeRow L 24318 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨73954,0⟩ ⟨352557,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01300 {P : Nat → Prop} (L : Laws P) : AtRow P 8766 124416 :=
  makeRow L 8766 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨21065,0⟩ ⟨315693,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01301 {P : Nat → Prop} (L : Laws P) : AtRow P 70974 124416 :=
  makeRow L 70974 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨227377,0⟩ ⟨463149,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01302 {P : Nat → Prop} (L : Laws P) : AtRow P 102078 124416 :=
  makeRow L 102078 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨206944,0⟩ ⟨536877,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01303 {P : Nat → Prop} (L : Laws P) : AtRow P 98046 124416 :=
  makeRow L 98046 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨353369,0⟩ ⟨844663,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01304 {P : Nat → Prop} (L : Laws P) : AtRow P 35838 124416 :=
  makeRow L 35838 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨114815,0⟩ ⟨608467,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01305 {P : Nat → Prop} (L : Laws P) : AtRow P 51390 124416 :=
  makeRow L 51390 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨104185,0⟩ ⟨500637,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01306 {P : Nat → Prop} (L : Laws P) : AtRow P 83646 124416 :=
  makeRow L 83646 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨200980,0⟩ ⟨246593,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01307 {P : Nat → Prop} (L : Laws P) : AtRow P 52542 124416 :=
  makeRow L 52542 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨168328,0⟩ ⟨209729,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01308 {P : Nat → Prop} (L : Laws P) : AtRow P 114750 124416 :=
  makeRow L 114750 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨261713,0⟩ ⟨283457,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01309 {P : Nat → Prop} (L : Laws P) : AtRow P 69822 124416 :=
  makeRow L 69822 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨167765,0⟩ ⟨553125,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01310 {P : Nat → Prop} (L : Laws P) : AtRow P 100926 124416 :=
  makeRow L 100926 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨306913,0⟩ ⟨400609,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01311 {P : Nat → Prop} (L : Laws P) : AtRow P 38718 124416 :=
  makeRow L 38718 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨93031,0⟩ ⟨290017,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01312 {P : Nat → Prop} (L : Laws P) : AtRow P 5886 124416 :=
  makeRow L 5886 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨15914,0⟩ ⟨154433,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01313 {P : Nat → Prop} (L : Laws P) : AtRow P 68094 124416 :=
  makeRow L 68094 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨174718,0⟩ ⟨228161,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01314 {P : Nat → Prop} (L : Laws P) : AtRow P 11542 124416 :=
  makeRow L 11542 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨39490,0⟩ ⟨322273,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01315 {P : Nat → Prop} (L : Laws P) : AtRow P 73750 124416 :=
  makeRow L 73750 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨265804,0⟩ ⟨469729,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01316 {P : Nat → Prop} (L : Laws P) : AtRow P 59206 124416 :=
  makeRow L 59206 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨160040,0⟩ ⟨367245,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01317 {P : Nat → Prop} (L : Laws P) : AtRow P 85414 124416 :=
  makeRow L 85414 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨273637,0⟩ ⟨497377,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01318 {P : Nat → Prop} (L : Laws P) : AtRow P 23206 124416 :=
  makeRow L 23206 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨55760,0⟩ ⟨349921,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01319 {P : Nat → Prop} (L : Laws P) : AtRow P 93190 124416 :=
  makeRow L 93190 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨335867,0⟩ ⟨515809,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01320 {P : Nat → Prop} (L : Laws P) : AtRow P 30982 124416 :=
  makeRow L 30982 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨67075,0⟩ ⟨368353,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01321 {P : Nat → Prop} (L : Laws P) : AtRow P 766 124416 :=
  makeRow L 766 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨2458,0⟩ ⟨445095,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01322 {P : Nat → Prop} (L : Laws P) : AtRow P 62974 124416 :=
  makeRow L 62974 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨226967,0⟩ ⟨666279,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01323 {P : Nat → Prop} (L : Laws P) : AtRow P 47422 124416 :=
  makeRow L 47422 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨162238,0⟩ ⟨610983,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01324 {P : Nat → Prop} (L : Laws P) : AtRow P 109630 124416 :=
  makeRow L 109630 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨285128,0⟩ ⟨832167,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01325 {P : Nat → Prop} (L : Laws P) : AtRow P 78526 124416 :=
  makeRow L 78526 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨212263,0⟩ ⟨721575,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01326 {P : Nat → Prop} (L : Laws P) : AtRow P 96022 124416 :=
  makeRow L 96022 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨307621,0⟩ ⟨783783,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01327 {P : Nat → Prop} (L : Laws P) : AtRow P 33814 124416 :=
  makeRow L 33814 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨81248,0⟩ ⟨562599,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01328 {P : Nat → Prop} (L : Laws P) : AtRow P 45478 124416 :=
  makeRow L 45478 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨163910,0⟩ ⟨604071,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01329 {P : Nat → Prop} (L : Laws P) : AtRow P 107686 124416 :=
  makeRow L 107686 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨310840,0⟩ ⟨825255,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01330 {P : Nat → Prop} (L : Laws P) : AtRow P 76582 124416 :=
  makeRow L 76582 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨261995,0⟩ ⟨714663,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01331 {P : Nat → Prop} (L : Laws P) : AtRow P 53254 124416 :=
  makeRow L 53254 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨191935,0⟩ ⟨631719,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01332 {P : Nat → Prop} (L : Laws P) : AtRow P 115462 124416 :=
  makeRow L 115462 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨234077,0⟩ ⟨852903,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01333 {P : Nat → Prop} (L : Laws P) : AtRow P 37702 124416 :=
  makeRow L 37702 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨114653,0⟩ ⟨576423,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01334 {P : Nat → Prop} (L : Laws P) : AtRow P 18118 124416 :=
  makeRow L 18118 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨52301,0⟩ ⟨270593,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01335 {P : Nat → Prop} (L : Laws P) : AtRow P 80326 124416 :=
  makeRow L 80326 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨231865,0⟩ ⟨388691,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01336 {P : Nat → Prop} (L : Laws P) : AtRow P 2566 124416 :=
  makeRow L 2566 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨8224,0⟩ ⟨361603,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01337 {P : Nat → Prop} (L : Laws P) : AtRow P 86545 124416 :=
  makeRow L 86545 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨233939,0⟩ ⟨316443,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01338 {P : Nat → Prop} (L : Laws P) : AtRow P 24337 124416 :=
  makeRow L 24337 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨51980,0⟩ ⟨223131,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01339 {P : Nat → Prop} (L : Laws P) : AtRow P 102097 124416 :=
  makeRow L 102097 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨327083,0⟩ ⟨339771,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01340 {P : Nat → Prop} (L : Laws P) : AtRow P 14545 124416 :=
  makeRow L 14545 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨33176,0⟩ ⟨208443,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01341 {P : Nat → Prop} (L : Laws P) : AtRow P 61201 124416 :=
  makeRow L 61201 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨130712,0⟩ ⟨278427,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01342 {P : Nat → Prop} (L : Laws P) : AtRow P 123409 124416 :=
  makeRow L 123409 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨296519,0⟩ ⟨371739,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01343 {P : Nat → Prop} (L : Laws P) : AtRow P 22225 124416 :=
  makeRow L 22225 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨71204,0⟩ ⟨494917,419904⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
