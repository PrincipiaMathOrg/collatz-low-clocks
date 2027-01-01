import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l00288 {P : Nat → Prop} (L : Laws P) : AtRow P 8025 10368 :=
  makeRow L 8025 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨21695,0⟩ ⟨46559,26244⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00289 {P : Nat → Prop} (L : Laws P) : AtRow P 2841 10368 :=
  makeRow L 2841 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨10939,0⟩ ⟨33437,26244⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00290 {P : Nat → Prop} (L : Laws P) : AtRow P 9753 10368 :=
  makeRow L 9753 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨26366,0⟩ ⟨50933,26244⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00291 {P : Nat → Prop} (L : Laws P) : AtRow P 5791 10368 :=
  makeRow L 5791 10368
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I]
    ⟨20875,0⟩ ⟨57455,36864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00292 {P : Nat → Prop} (L : Laws P) : AtRow P 7303 10368 :=
  makeRow L 7303 10368
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨28112,0⟩ ⟨59643,34992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00293 {P : Nat → Prop} (L : Laws P) : AtRow P 703 10368 :=
  makeRow L 703 10368
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨2711,0⟩ ⟨28025,26244⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00294 {P : Nat → Prop} (L : Laws P) : AtRow P 5887 10368 :=
  makeRow L 5887 10368
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨17905,0⟩ ⟨41147,26244⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00295 {P : Nat → Prop} (L : Laws P) : AtRow P 9775 10368 :=
  makeRow L 9775 10368
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨20879,0⟩ ⟨76483,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00296 {P : Nat → Prop} (L : Laws P) : AtRow P 2971 10368 :=
  makeRow L 2971 10368
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨10712,0⟩ ⟨50649,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00297 {P : Nat → Prop} (L : Laws P) : AtRow P 523 10368 :=
  makeRow L 523 10368
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨1679,0⟩ ⟨13785,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00298 {P : Nat → Prop} (L : Laws P) : AtRow P 5707 10368 :=
  makeRow L 5707 10368
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨12191,0⟩ ⟨61039,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00299 {P : Nat → Prop} (L : Laws P) : AtRow P 10374 20736 :=
  makeRow L 10374 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨33238,0⟩ ⟨104999,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00300 {P : Nat → Prop} (L : Laws P) : AtRow P 17286 20736 :=
  makeRow L 17286 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨41536,0⟩ ⟨128327,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00301 {P : Nat → Prop} (L : Laws P) : AtRow P 1158 20736 :=
  makeRow L 1158 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨4178,0⟩ ⟨73895,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00302 {P : Nat → Prop} (L : Laws P) : AtRow P 14982 20736 :=
  makeRow L 14982 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨32000,0⟩ ⟨120551,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00303 {P : Nat → Prop} (L : Laws P) : AtRow P 8070 20736 :=
  makeRow L 8070 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨29089,0⟩ ⟨97223,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00304 {P : Nat → Prop} (L : Laws P) : AtRow P 12678 20736 :=
  makeRow L 12678 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨40619,0⟩ ⟨112775,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00305 {P : Nat → Prop} (L : Laws P) : AtRow P 5766 20736 :=
  makeRow L 5766 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨12317,0⟩ ⟨89447,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00306 {P : Nat → Prop} (L : Laws P) : AtRow P 19590 20736 :=
  makeRow L 19590 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨47072,0⟩ ⟨136103,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00307 {P : Nat → Prop} (L : Laws P) : AtRow P 1878 20736 :=
  makeRow L 1878 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨5351,0⟩ ⟨42933,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00308 {P : Nat → Prop} (L : Laws P) : AtRow P 15702 20736 :=
  makeRow L 15702 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨44717,0⟩ ⟨69177,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00309 {P : Nat → Prop} (L : Laws P) : AtRow P 8790 20736 :=
  makeRow L 8790 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨25034,0⟩ ⟨56055,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00310 {P : Nat → Prop} (L : Laws P) : AtRow P 4758 20736 :=
  makeRow L 4758 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨11435,0⟩ ⟨80575,65536⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00311 {P : Nat → Prop} (L : Laws P) : AtRow P 13398 20736 :=
  makeRow L 13398 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨38156,0⟩ ⟨64803,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00312 {P : Nat → Prop} (L : Laws P) : AtRow P 6486 20736 :=
  makeRow L 6486 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨18473,0⟩ ⟨51681,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00313 {P : Nat → Prop} (L : Laws P) : AtRow P 9942 20736 :=
  makeRow L 9942 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨21236,0⟩ ⟨116483,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00314 {P : Nat → Prop} (L : Laws P) : AtRow P 20310 20736 :=
  makeRow L 20310 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨57839,0⟩ ⟨77925,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00315 {P : Nat → Prop} (L : Laws P) : AtRow P 11094 20736 :=
  makeRow L 11094 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨31595,0⟩ ⟨60429,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00316 {P : Nat → Prop} (L : Laws P) : AtRow P 4182 20736 :=
  makeRow L 4182 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨11912,0⟩ ⟨47307,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00317 {P : Nat → Prop} (L : Laws P) : AtRow P 18006 20736 :=
  makeRow L 18006 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨51278,0⟩ ⟨73551,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00318 {P : Nat → Prop} (L : Laws P) : AtRow P 7998 20736 :=
  makeRow L 7998 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨18244,0⟩ ⟨54551,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00319 {P : Nat → Prop} (L : Laws P) : AtRow P 2814 20736 :=
  makeRow L 2814 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨9019,0⟩ ⟨89419,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00320 {P : Nat → Prop} (L : Laws P) : AtRow P 13182 20736 :=
  makeRow L 13182 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨37541,0⟩ ⟨64393,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00321 {P : Nat → Prop} (L : Laws P) : AtRow P 6270 20736 :=
  makeRow L 6270 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨17858,0⟩ ⟨51271,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00322 {P : Nat → Prop} (L : Laws P) : AtRow P 16638 20736 :=
  makeRow L 16638 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨35537,0⟩ ⟨141907,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00323 {P : Nat → Prop} (L : Laws P) : AtRow P 9726 20736 :=
  makeRow L 9726 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨35537,0⟩ ⟨115663,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00324 {P : Nat → Prop} (L : Laws P) : AtRow P 20094 20736 :=
  makeRow L 20094 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨57224,0⟩ ⟨77515,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00325 {P : Nat → Prop} (L : Laws P) : AtRow P 510 20736 :=
  makeRow L 510 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨1382,0⟩ ⟨80671,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00326 {P : Nat → Prop} (L : Laws P) : AtRow P 10878 20736 :=
  makeRow L 10878 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨30980,0⟩ ⟨60019,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00327 {P : Nat → Prop} (L : Laws P) : AtRow P 3966 20736 :=
  makeRow L 3966 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨11297,0⟩ ⟨46897,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00328 {P : Nat → Prop} (L : Laws P) : AtRow P 14334 20736 :=
  makeRow L 14334 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨29062,0⟩ ⟨133159,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00329 {P : Nat → Prop} (L : Laws P) : AtRow P 7422 20736 :=
  makeRow L 7422 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨15854,0⟩ ⟨106915,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00330 {P : Nat → Prop} (L : Laws P) : AtRow P 17790 20736 :=
  makeRow L 17790 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨50663,0⟩ ⟨73141,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00331 {P : Nat → Prop} (L : Laws P) : AtRow P 1662 20736 :=
  makeRow L 1662 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨4736,0⟩ ⟨42523,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00332 {P : Nat → Prop} (L : Laws P) : AtRow P 12030 20736 :=
  makeRow L 12030 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨27440,0⟩ ⟨124411,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00333 {P : Nat → Prop} (L : Laws P) : AtRow P 5118 20736 :=
  makeRow L 5118 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨16400,0⟩ ⟨98167,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00334 {P : Nat → Prop} (L : Laws P) : AtRow P 15486 20736 :=
  makeRow L 15486 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨44102,0⟩ ⟨68767,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00335 {P : Nat → Prop} (L : Laws P) : AtRow P 8574 20736 :=
  makeRow L 8574 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨24419,0⟩ ⟨55645,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00336 {P : Nat → Prop} (L : Laws P) : AtRow P 18942 20736 :=
  makeRow L 18942 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨48605,0⟩ ⟨150655,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00337 {P : Nat → Prop} (L : Laws P) : AtRow P 894 20736 :=
  makeRow L 894 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨2549,0⟩ ⟨41065,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00338 {P : Nat → Prop} (L : Laws P) : AtRow P 14718 20736 :=
  makeRow L 14718 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨41915,0⟩ ⟨67309,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00339 {P : Nat → Prop} (L : Laws P) : AtRow P 7806 20736 :=
  makeRow L 7806 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨22232,0⟩ ⟨54187,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00340 {P : Nat → Prop} (L : Laws P) : AtRow P 12414 20736 :=
  makeRow L 12414 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨35354,0⟩ ⟨62935,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00341 {P : Nat → Prop} (L : Laws P) : AtRow P 19326 20736 :=
  makeRow L 19326 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨55037,0⟩ ⟨76057,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00342 {P : Nat → Prop} (L : Laws P) : AtRow P 3198 20736 :=
  makeRow L 3198 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨9110,0⟩ ⟨45439,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00343 {P : Nat → Prop} (L : Laws P) : AtRow P 17022 20736 :=
  makeRow L 17022 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨48476,0⟩ ⟨71683,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00344 {P : Nat → Prop} (L : Laws P) : AtRow P 10110 20736 :=
  makeRow L 10110 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨28793,0⟩ ⟨58561,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00345 {P : Nat → Prop} (L : Laws P) : AtRow P 2694 20736 :=
  makeRow L 2694 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨5756,0⟩ ⟨79079,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00346 {P : Nat → Prop} (L : Laws P) : AtRow P 9606 20736 :=
  makeRow L 9606 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨34625,0⟩ ⟨102407,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00347 {P : Nat → Prop} (L : Laws P) : AtRow P 390 20736 :=
  makeRow L 390 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨1253,0⟩ ⟨71303,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00348 {P : Nat → Prop} (L : Laws P) : AtRow P 14214 20736 :=
  makeRow L 14214 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨41033,0⟩ ⟨117959,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00349 {P : Nat → Prop} (L : Laws P) : AtRow P 7302 20736 :=
  makeRow L 7302 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨14806,0⟩ ⟨94631,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00350 {P : Nat → Prop} (L : Laws P) : AtRow P 11910 20736 :=
  makeRow L 11910 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨25439,0⟩ ⟨110183,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00351 {P : Nat → Prop} (L : Laws P) : AtRow P 4998 20736 :=
  makeRow L 4998 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨10135,0⟩ ⟨86855,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00352 {P : Nat → Prop} (L : Laws P) : AtRow P 18822 20736 :=
  makeRow L 18822 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨60302,0⟩ ⟨133511,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00353 {P : Nat → Prop} (L : Laws P) : AtRow P 1110 20736 :=
  makeRow L 1110 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨3164,0⟩ ⟨41475,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00354 {P : Nat → Prop} (L : Laws P) : AtRow P 14934 20736 :=
  makeRow L 14934 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨42530,0⟩ ⟨67719,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00355 {P : Nat → Prop} (L : Laws P) : AtRow P 8022 20736 :=
  makeRow L 8022 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨22847,0⟩ ⟨54597,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00356 {P : Nat → Prop} (L : Laws P) : AtRow P 5718 20736 :=
  makeRow L 5718 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨16286,0⟩ ⟨50223,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00357 {P : Nat → Prop} (L : Laws P) : AtRow P 19542 20736 :=
  makeRow L 19542 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨55652,0⟩ ⟨76467,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00358 {P : Nat → Prop} (L : Laws P) : AtRow P 3414 20736 :=
  makeRow L 3414 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨9725,0⟩ ⟨45849,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00359 {P : Nat → Prop} (L : Laws P) : AtRow P 17238 20736 :=
  makeRow L 17238 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨49091,0⟩ ⟨72093,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00360 {P : Nat → Prop} (L : Laws P) : AtRow P 10326 20736 :=
  makeRow L 10326 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨29408,0⟩ ⟨58971,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00361 {P : Nat → Prop} (L : Laws P) : AtRow P 2646 20736 :=
  makeRow L 2646 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨7538,0⟩ ⟨44391,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00362 {P : Nat → Prop} (L : Laws P) : AtRow P 16470 20736 :=
  makeRow L 16470 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨46904,0⟩ ⟨70635,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00363 {P : Nat → Prop} (L : Laws P) : AtRow P 9558 20736 :=
  makeRow L 9558 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨27221,0⟩ ⟨57513,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00364 {P : Nat → Prop} (L : Laws P) : AtRow P 342 20736 :=
  makeRow L 342 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨977,0⟩ ⟨40017,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00365 {P : Nat → Prop} (L : Laws P) : AtRow P 14166 20736 :=
  makeRow L 14166 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨40343,0⟩ ⟨66261,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00366 {P : Nat → Prop} (L : Laws P) : AtRow P 7254 20736 :=
  makeRow L 7254 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨20660,0⟩ ⟨53139,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00367 {P : Nat → Prop} (L : Laws P) : AtRow P 11862 20736 :=
  makeRow L 11862 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨33782,0⟩ ⟨61887,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00368 {P : Nat → Prop} (L : Laws P) : AtRow P 4950 20736 :=
  makeRow L 4950 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨14099,0⟩ ⟨48765,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00369 {P : Nat → Prop} (L : Laws P) : AtRow P 18774 20736 :=
  makeRow L 18774 20736
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨53465,0⟩ ⟨75009,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00370 {P : Nat → Prop} (L : Laws P) : AtRow P 1926 20736 :=
  makeRow L 1926 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨3907,0⟩ ⟨76487,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00371 {P : Nat → Prop} (L : Laws P) : AtRow P 15750 20736 :=
  makeRow L 15750 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨47899,0⟩ ⟨123143,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00372 {P : Nat → Prop} (L : Laws P) : AtRow P 8838 20736 :=
  makeRow L 8838 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨18878,0⟩ ⟨99815,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00373 {P : Nat → Prop} (L : Laws P) : AtRow P 13446 20736 :=
  makeRow L 13446 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨43669,0⟩ ⟨115367,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00374 {P : Nat → Prop} (L : Laws P) : AtRow P 6534 20736 :=
  makeRow L 6534 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨20936,0⟩ ⟨92039,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00375 {P : Nat → Prop} (L : Laws P) : AtRow P 20358 20736 :=
  makeRow L 20358 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨66113,0⟩ ⟨138695,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00376 {P : Nat → Prop} (L : Laws P) : AtRow P 11142 20736 :=
  makeRow L 11142 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨33886,0⟩ ⟨107591,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00377 {P : Nat → Prop} (L : Laws P) : AtRow P 4230 20736 :=
  makeRow L 4230 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨13555,0⟩ ⟨84263,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00378 {P : Nat → Prop} (L : Laws P) : AtRow P 18054 20736 :=
  makeRow L 18054 20736
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨38561,0⟩ ⟨130919,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00379 {P : Nat → Prop} (L : Laws P) : AtRow P 126 20736 :=
  makeRow L 126 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨362,0⟩ ⟨39607,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00380 {P : Nat → Prop} (L : Laws P) : AtRow P 13950 20736 :=
  makeRow L 13950 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨39728,0⟩ ⟨65851,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00381 {P : Nat → Prop} (L : Laws P) : AtRow P 7038 20736 :=
  makeRow L 7038 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨20045,0⟩ ⟨52729,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00382 {P : Nat → Prop} (L : Laws P) : AtRow P 11646 20736 :=
  makeRow L 11646 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨33167,0⟩ ⟨61477,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00383 {P : Nat → Prop} (L : Laws P) : AtRow P 4734 20736 :=
  makeRow L 4734 20736
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨13484,0⟩ ⟨48355,39366⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
