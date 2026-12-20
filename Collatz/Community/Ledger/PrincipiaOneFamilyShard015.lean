import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l01440 {P : Nat → Prop} (L : Laws P) : AtRow P 80379 124416 :=
  makeRow L 80379 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨171671,0⟩ ⟨728163,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01441 {P : Nat → Prop} (L : Laws P) : AtRow P 33723 124416 :=
  makeRow L 33723 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨82135,0⟩ ⟨562275,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01442 {P : Nat → Prop} (L : Laws P) : AtRow P 105723 124416 :=
  makeRow L 105723 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨338699,0⟩ ⟨517815,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01443 {P : Nat → Prop} (L : Laws P) : AtRow P 24075 124416 :=
  makeRow L 24075 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨57848,0⟩ ⟨334107,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01444 {P : Nat → Prop} (L : Laws P) : AtRow P 55179 124416 :=
  makeRow L 55179 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨111866,0⟩ ⟨404091,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01445 {P : Nat → Prop} (L : Laws P) : AtRow P 117387 124416 :=
  makeRow L 117387 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨376066,0⟩ ⟨544059,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01446 {P : Nat → Prop} (L : Laws P) : AtRow P 95343 124416 :=
  makeRow L 95343 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨229084,0⟩ ⟨278133,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01447 {P : Nat → Prop} (L : Laws P) : AtRow P 3975 124416 :=
  makeRow L 3975 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨13603,0⟩ ⟨324991,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01448 {P : Nat → Prop} (L : Laws P) : AtRow P 97287 124416 :=
  makeRow L 97287 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨233755,0⟩ ⟨561187,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01449 {P : Nat → Prop} (L : Laws P) : AtRow P 105351 124416 :=
  makeRow L 105351 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨379696,0⟩ ⟨544635,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01450 {P : Nat → Prop} (L : Laws P) : AtRow P 93351 124416 :=
  makeRow L 93351 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨341038,0⟩ ⟨258095,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01451 {P : Nat → Prop} (L : Laws P) : AtRow P 55335 124416 :=
  makeRow L 55335 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨149576,0⟩ ⟨511871,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01452 {P : Nat → Prop} (L : Laws P) : AtRow P 15591 124416 :=
  makeRow L 15591 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨49951,0⟩ ⟨165935,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01453 {P : Nat → Prop} (L : Laws P) : AtRow P 77799 124416 :=
  makeRow L 77799 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨186931,0⟩ ⟨239663,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01454 {P : Nat → Prop} (L : Laws P) : AtRow P 88455 124416 :=
  makeRow L 88455 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨283379,0⟩ ⟨378439,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01455 {P : Nat → Prop} (L : Laws P) : AtRow P 96231 124416 :=
  makeRow L 96231 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨329215,0⟩ ⟨628329,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01456 {P : Nat → Prop} (L : Laws P) : AtRow P 615 124416 :=
  makeRow L 615 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨1874,0⟩ ⟨148186,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01457 {P : Nat → Prop} (L : Laws P) : AtRow P 62823 124416 :=
  makeRow L 62823 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨214924,0⟩ ⟨221914,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01458 {P : Nat → Prop} (L : Laws P) : AtRow P 93927 124416 :=
  makeRow L 93927 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨200606,0⟩ ⟨258778,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01459 {P : Nat → Prop} (L : Laws P) : AtRow P 31719 124416 :=
  makeRow L 31719 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨85741,0⟩ ⟨185050,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01460 {P : Nat → Prop} (L : Laws P) : AtRow P 87015 124416 :=
  makeRow L 87015 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨264610,0⟩ ⟨356791,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01461 {P : Nat → Prop} (L : Laws P) : AtRow P 24807 124416 :=
  makeRow L 24807 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨80561,0⟩ ⟨251815,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01462 {P : Nat → Prop} (L : Laws P) : AtRow P 47271 124416 :=
  makeRow L 47271 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨113581,0⟩ ⟨203482,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01463 {P : Nat → Prop} (L : Laws P) : AtRow P 109479 124416 :=
  makeRow L 109479 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨295930,0⟩ ⟨277210,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01464 {P : Nat → Prop} (L : Laws P) : AtRow P 16167 124416 :=
  makeRow L 16167 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨43703,0⟩ ⟨166618,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01465 {P : Nat → Prop} (L : Laws P) : AtRow P 36903 124416 :=
  makeRow L 36903 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨112223,0⟩ ⟨459383,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01466 {P : Nat → Prop} (L : Laws P) : AtRow P 78375 124416 :=
  makeRow L 78375 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨214745,0⟩ ⟨240346,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01467 {P : Nat → Prop} (L : Laws P) : AtRow P 102567 124416 :=
  makeRow L 102567 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨369662,0⟩ ⟨383035,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01468 {P : Nat → Prop} (L : Laws P) : AtRow P 23943 124416 :=
  makeRow L 23943 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨61436,0⟩ ⟨175834,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01469 {P : Nat → Prop} (L : Laws P) : AtRow P 55047 124416 :=
  makeRow L 55047 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨198397,0⟩ ⟨212698,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01470 {P : Nat → Prop} (L : Laws P) : AtRow P 117255 124416 :=
  makeRow L 117255 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨375643,0⟩ ⟨286426,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01471 {P : Nat → Prop} (L : Laws P) : AtRow P 37767 124416 :=
  makeRow L 37767 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨77612,0⟩ ⟨615791,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01472 {P : Nat → Prop} (L : Laws P) : AtRow P 84207 124416 :=
  makeRow L 84207 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨259565,0⟩ ⟨247258,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01473 {P : Nat → Prop} (L : Laws P) : AtRow P 21999 124416 :=
  makeRow L 21999 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨73405,0⟩ ⟨173530,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01474 {P : Nat → Prop} (L : Laws P) : AtRow P 53103 124416 :=
  makeRow L 53103 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨129335,0⟩ ⟨210394,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01475 {P : Nat → Prop} (L : Laws P) : AtRow P 115311 124416 :=
  makeRow L 115311 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨415592,0⟩ ⟨284122,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01476 {P : Nat → Prop} (L : Laws P) : AtRow P 6447 124416 :=
  makeRow L 6447 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨20657,0⟩ ⟨155098,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01477 {P : Nat → Prop} (L : Laws P) : AtRow P 68655 124416 :=
  makeRow L 68655 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨185581,0⟩ ⟨228826,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01478 {P : Nat → Prop} (L : Laws P) : AtRow P 99759 124416 :=
  makeRow L 99759 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨359542,0⟩ ⟨265690,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01479 {P : Nat → Prop} (L : Laws P) : AtRow P 37551 124416 :=
  makeRow L 37551 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨135340,0⟩ ⟨191962,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01480 {P : Nat → Prop} (L : Laws P) : AtRow P 90399 124416 :=
  makeRow L 90399 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨217205,0⟩ ⟨725003,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01481 {P : Nat → Prop} (L : Laws P) : AtRow P 28191 124416 :=
  makeRow L 28191 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨101606,0⟩ ⟨515051,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01482 {P : Nat → Prop} (L : Laws P) : AtRow P 59295 124416 :=
  makeRow L 59295 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨160280,0⟩ ⟨620027,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01483 {P : Nat → Prop} (L : Laws P) : AtRow P 121503 124416 :=
  makeRow L 121503 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨249685,0⟩ ⟨829979,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01484 {P : Nat → Prop} (L : Laws P) : AtRow P 35967 124416 :=
  makeRow L 35967 124416
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨129631,0⟩ ⟨541295,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01485 {P : Nat → Prop} (L : Laws P) : AtRow P 20415 124416 :=
  makeRow L 20415 124416
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨78575,0⟩ ⟨488807,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01486 {P : Nat → Prop} (L : Laws P) : AtRow P 82623 124416 :=
  makeRow L 82623 124416
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨223337,0⟩ ⟨698759,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01487 {P : Nat → Prop} (L : Laws P) : AtRow P 18111 124416 :=
  makeRow L 18111 124416
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨58816,0⟩ ⟨168922,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01488 {P : Nat → Prop} (L : Laws P) : AtRow P 80319 124416 :=
  makeRow L 80319 124416
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨217109,0⟩ ⟨242650,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01489 {P : Nat → Prop} (L : Laws P) : AtRow P 95871 124416 :=
  makeRow L 95871 124416
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨245987,0⟩ ⟨261082,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01490 {P : Nat → Prop} (L : Laws P) : AtRow P 88095 124416 :=
  makeRow L 88095 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨317504,0⟩ ⟨251866,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01491 {P : Nat → Prop} (L : Laws P) : AtRow P 25887 124416 :=
  makeRow L 25887 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨78724,0⟩ ⟨178138,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01492 {P : Nat → Prop} (L : Laws P) : AtRow P 56991 124416 :=
  makeRow L 56991 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨205403,0⟩ ⟨215002,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01493 {P : Nat → Prop} (L : Laws P) : AtRow P 119199 124416 :=
  makeRow L 119199 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R]
    ⟨344072,0⟩ ⟨288730,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01494 {P : Nat → Prop} (L : Laws P) : AtRow P 60831 124416 :=
  makeRow L 60831 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨164432,0⟩ ⟨351681,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01495 {P : Nat → Prop} (L : Laws P) : AtRow P 123039 124416 :=
  makeRow L 123039 124416
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨399551,0⟩ ⟨469779,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01496 {P : Nat → Prop} (L : Laws P) : AtRow P 119151 124416 :=
  makeRow L 119151 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨265037,0⟩ ⟨693597,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01497 {P : Nat → Prop} (L : Laws P) : AtRow P 121095 124416 :=
  makeRow L 121095 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I]
    ⟨466060,0⟩ ⟨699133,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01498 {P : Nat → Prop} (L : Laws P) : AtRow P 4455 124416 :=
  makeRow L 4455 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨13736,0⟩ ⟨163103,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01499 {P : Nat → Prop} (L : Laws P) : AtRow P 66663 124416 :=
  makeRow L 66663 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨202721,0⟩ ⟨241835,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01500 {P : Nat → Prop} (L : Laws P) : AtRow P 51111 124416 :=
  makeRow L 51111 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H]
    ⟨174857,0⟩ ⟨666457,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01501 {P : Nat → Prop} (L : Laws P) : AtRow P 20007 124416 :=
  makeRow L 20007 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H]
    ⟨64973,0⟩ ⟨548359,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01502 {P : Nat → Prop} (L : Laws P) : AtRow P 82215 124416 :=
  makeRow L 82215 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H]
    ⟨296312,0⟩ ⟨784555,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01503 {P : Nat → Prop} (L : Laws P) : AtRow P 122247 124416 :=
  makeRow L 122247 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨418217,0⟩ ⟨584685,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01504 {P : Nat → Prop} (L : Laws P) : AtRow P 16263 124416 :=
  makeRow L 16263 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨50134,0⟩ ⟨534145,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01505 {P : Nat → Prop} (L : Laws P) : AtRow P 98815 124416 :=
  makeRow L 98815 124416
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨380311,0⟩ ⟨423791,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01506 {P : Nat → Prop} (L : Laws P) : AtRow P 36607 124416 :=
  makeRow L 36607 124416
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨89159,0⟩ ⟨305693,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01507 {P : Nat → Prop} (L : Laws P) : AtRow P 12271 124416 :=
  makeRow L 12271 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨33172,0⟩ ⟨273375,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01508 {P : Nat → Prop} (L : Laws P) : AtRow P 95791 124416 :=
  makeRow L 95791 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.I,.I]
    ⟨204587,0⟩ ⟨782959,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01509 {P : Nat → Prop} (L : Laws P) : AtRow P 33583 124416 :=
  makeRow L 33583 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.I,.I]
    ⟨103522,0⟩ ⟨561775,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01510 {P : Nat → Prop} (L : Laws P) : AtRow P 96871 124416 :=
  makeRow L 96871 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨279623,0⟩ ⟨630151,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01511 {P : Nat → Prop} (L : Laws P) : AtRow P 50215 124416 :=
  makeRow L 50215 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨143300,0⟩ ⟨331527,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01512 {P : Nat → Prop} (L : Laws P) : AtRow P 112423 124416 :=
  makeRow L 112423 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨243385,0⟩ ⟨449625,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01513 {P : Nat → Prop} (L : Laws P) : AtRow P 89095 124416 :=
  makeRow L 89095 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨214072,0⟩ ⟨540451,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01514 {P : Nat → Prop} (L : Laws P) : AtRow P 120199 124416 :=
  makeRow L 120199 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨288806,0⟩ ⟨619183,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01515 {P : Nat → Prop} (L : Laws P) : AtRow P 107527 124416 :=
  makeRow L 107527 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨367859,0⟩ ⟨587107,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01516 {P : Nat → Prop} (L : Laws P) : AtRow P 14215 124416 :=
  makeRow L 14215 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨52645,0⟩ ⟨350911,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01517 {P : Nat → Prop} (L : Laws P) : AtRow P 115303 124416 :=
  makeRow L 115303 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨350632,0⟩ ⟨682639,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01518 {P : Nat → Prop} (L : Laws P) : AtRow P 6439 124416 :=
  makeRow L 6439 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨17408,0⟩ ⟨248421,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01519 {P : Nat → Prop} (L : Laws P) : AtRow P 68647 124416 :=
  makeRow L 68647 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨150643,0⟩ ⟨366519,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01520 {P : Nat → Prop} (L : Laws P) : AtRow P 78439 124416 :=
  makeRow L 78439 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨268348,0⟩ ⟨577663,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01521 {P : Nat → Prop} (L : Laws P) : AtRow P 98695 124416 :=
  makeRow L 98695 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨316184,0⟩ ⟨793287,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01522 {P : Nat → Prop} (L : Laws P) : AtRow P 117127 124416 :=
  makeRow L 117127 124416
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨375233,0⟩ ⟨858823,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01523 {P : Nat → Prop} (L : Laws P) : AtRow P 5095 124416 :=
  makeRow L 5095 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨13775,0⟩ ⟨306991,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01524 {P : Nat → Prop} (L : Laws P) : AtRow P 67303 124416 :=
  makeRow L 67303 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨143744,0⟩ ⟨454447,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01525 {P : Nat → Prop} (L : Laws P) : AtRow P 20647 124416 :=
  makeRow L 20647 124416
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨74417,0⟩ ⟨343855,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01526 {P : Nat → Prop} (L : Laws P) : AtRow P 46063 124416 :=
  makeRow L 46063 124416
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H]
    ⟨166018,0⟩ ⟨606151,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01527 {P : Nat → Prop} (L : Laws P) : AtRow P 93691 124416 :=
  makeRow L 93691 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H]
    ⟨200102,0⟩ ⟨775495,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01528 {P : Nat → Prop} (L : Laws P) : AtRow P 31483 124416 :=
  makeRow L 31483 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H]
    ⟨118180,0⟩ ⟨554311,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01529 {P : Nat → Prop} (L : Laws P) : AtRow P 59131 124416 :=
  makeRow L 59131 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨213116,0⟩ ⟨619473,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01530 {P : Nat → Prop} (L : Laws P) : AtRow P 121339 124416 :=
  makeRow L 121339 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨259151,0⟩ ⟨829425,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01531 {P : Nat → Prop} (L : Laws P) : AtRow P 47035 124416 :=
  makeRow L 47035 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H]
    ⟨113014,0⟩ ⟨609607,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01532 {P : Nat → Prop} (L : Laws P) : AtRow P 9355 124416 :=
  makeRow L 9355 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨22480,0⟩ ⟨267543,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01533 {P : Nat → Prop} (L : Laws P) : AtRow P 71563 124416 :=
  makeRow L 71563 124416
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨275428,0⟩ ⟨391959,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01534 {P : Nat → Prop} (L : Laws P) : AtRow P 28795 124416 :=
  makeRow L 28795 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨110827,0⟩ ⟨306423,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01535 {P : Nat → Prop} (L : Laws P) : AtRow P 59899 124416 :=
  makeRow L 59899 124416
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨127931,0⟩ ⟨368631,248832⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
