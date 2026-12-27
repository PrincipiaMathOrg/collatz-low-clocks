import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l06432 {P : Nat → Prop} (L : Laws P) : AtRow P 86550 124416 :=
  makeRow L 86550 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨311936,0⟩ ⟨801015,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06433 {P : Nat → Prop} (L : Laws P) : AtRow P 24342 124416 :=
  makeRow L 24342 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨77986,0⟩ ⟨564819,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06434 {P : Nat → Prop} (L : Laws P) : AtRow P 65814 124416 :=
  makeRow L 65814 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨168868,0⟩ ⟨642029,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06435 {P : Nat → Prop} (L : Laws P) : AtRow P 55446 124416 :=
  makeRow L 55446 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨113942,0⟩ ⟨682918,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06436 {P : Nat → Prop} (L : Laws P) : AtRow P 110742 124416 :=
  makeRow L 110742 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨252572,0⟩ ⟨669652,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06437 {P : Nat → Prop} (L : Laws P) : AtRow P 17430 124416 :=
  makeRow L 17430 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨41882,0⟩ ⟨538575,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06438 {P : Nat → Prop} (L : Laws P) : AtRow P 79638 124416 :=
  makeRow L 79638 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨255133,0⟩ ⟨774771,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06439 {P : Nat → Prop} (L : Laws P) : AtRow P 46806 124416 :=
  makeRow L 46806 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨99968,0⟩ ⟨650111,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06440 {P : Nat → Prop} (L : Laws P) : AtRow P 60630 124416 :=
  makeRow L 60630 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨194239,0⟩ ⟨702599,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06441 {P : Nat → Prop} (L : Laws P) : AtRow P 102102 124416 :=
  makeRow L 102102 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨218066,0⟩ ⟨860063,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06442 {P : Nat → Prop} (L : Laws P) : AtRow P 39894 124416 :=
  makeRow L 39894 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨143785,0⟩ ⟨623869,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06443 {P : Nat → Prop} (L : Laws P) : AtRow P 1302 124416 :=
  makeRow L 1302 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨2642,0⟩ ⟨424301,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06444 {P : Nat → Prop} (L : Laws P) : AtRow P 42774 124416 :=
  makeRow L 42774 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨137035,0⟩ ⟨564269,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06445 {P : Nat → Prop} (L : Laws P) : AtRow P 84246 124416 :=
  makeRow L 84246 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨192143,0⟩ ⟨704237,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06446 {P : Nat → Prop} (L : Laws P) : AtRow P 22038 124416 :=
  makeRow L 22038 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨80515,0⟩ ⟨494285,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06447 {P : Nat → Prop} (L : Laws P) : AtRow P 63510 124416 :=
  makeRow L 63510 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨232022,0⟩ ⟨634253,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06448 {P : Nat → Prop} (L : Laws P) : AtRow P 104982 124416 :=
  makeRow L 104982 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨212831,0⟩ ⟨774221,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06449 {P : Nat → Prop} (L : Laws P) : AtRow P 115350 124416 :=
  makeRow L 115350 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨253130,0⟩ ⟨809213,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06450 {P : Nat → Prop} (L : Laws P) : AtRow P 8214 124416 :=
  makeRow L 8214 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨29608,0⟩ ⟨447629,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06451 {P : Nat → Prop} (L : Laws P) : AtRow P 49686 124416 :=
  makeRow L 49686 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨127487,0⟩ ⟨587597,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06452 {P : Nat → Prop} (L : Laws P) : AtRow P 91158 124416 :=
  makeRow L 91158 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨219029,0⟩ ⟨727565,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06453 {P : Nat → Prop} (L : Laws P) : AtRow P 28950 124416 :=
  makeRow L 28950 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨104342,0⟩ ⟨517613,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06454 {P : Nat → Prop} (L : Laws P) : AtRow P 70422 124416 :=
  makeRow L 70422 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨253810,0⟩ ⟨657581,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06455 {P : Nat → Prop} (L : Laws P) : AtRow P 111894 124416 :=
  makeRow L 111894 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨344909,0⟩ ⟨797549,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06456 {P : Nat → Prop} (L : Laws P) : AtRow P 104406 124416 :=
  makeRow L 104406 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨282218,0⟩ ⟨610195,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06457 {P : Nat → Prop} (L : Laws P) : AtRow P 14550 124416 :=
  makeRow L 14550 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨52444,0⟩ ⟨527639,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06458 {P : Nat → Prop} (L : Laws P) : AtRow P 97494 124416 :=
  makeRow L 97494 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨312337,0⟩ ⟨842567,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06459 {P : Nat → Prop} (L : Laws P) : AtRow P 35286 124416 :=
  makeRow L 35286 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨84785,0⟩ ⟨359332,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06460 {P : Nat → Prop} (L : Laws P) : AtRow P 49110 124416 :=
  makeRow L 49110 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨118000,0⟩ ⟨292827,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06461 {P : Nat → Prop} (L : Laws P) : AtRow P 90582 124416 :=
  makeRow L 90582 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨326468,0⟩ ⟨483748,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06462 {P : Nat → Prop} (L : Laws P) : AtRow P 28374 124416 :=
  makeRow L 28374 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨60602,0⟩ ⟨580127,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06463 {P : Nat → Prop} (L : Laws P) : AtRow P 111318 124416 :=
  makeRow L 111318 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨237749,0⟩ ⟨895055,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06464 {P : Nat → Prop} (L : Laws P) : AtRow P 23190 124416 :=
  makeRow L 23190 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨59504,0⟩ ⟨332116,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06465 {P : Nat → Prop} (L : Laws P) : AtRow P 12822 124416 :=
  makeRow L 12822 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨29246,0⟩ ⟨308788,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06466 {P : Nat → Prop} (L : Laws P) : AtRow P 54294 124416 :=
  makeRow L 54294 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨185747,0⟩ ⟨402100,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06467 {P : Nat → Prop} (L : Laws P) : AtRow P 75030 124416 :=
  makeRow L 75030 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨202813,0⟩ ⟨448756,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06468 {P : Nat → Prop} (L : Laws P) : AtRow P 116502 124416 :=
  makeRow L 116502 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨373231,0⟩ ⟨542068,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06469 {P : Nat → Prop} (L : Laws P) : AtRow P 88854 124416 :=
  makeRow L 88854 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨320240,0⟩ ⟨568723,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06470 {P : Nat → Prop} (L : Laws P) : AtRow P 26646 124416 :=
  makeRow L 26646 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨91162,0⟩ ⟨402835,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06471 {P : Nat → Prop} (L : Laws P) : AtRow P 50838 124416 :=
  makeRow L 50838 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨162869,0⟩ ⟨394324,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06472 {P : Nat → Prop} (L : Laws P) : AtRow P 92310 124416 :=
  makeRow L 92310 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨221797,0⟩ ⟨731453,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06473 {P : Nat → Prop} (L : Laws P) : AtRow P 19734 124416 :=
  makeRow L 19734 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨56966,0⟩ ⟨324340,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06474 {P : Nat → Prop} (L : Laws P) : AtRow P 61206 124416 :=
  makeRow L 61206 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨196084,0⟩ ⟨626477,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06475 {P : Nat → Prop} (L : Laws P) : AtRow P 102678 124416 :=
  makeRow L 102678 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H]
    ⟨277547,0⟩ ⟨807449,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06476 {P : Nat → Prop} (L : Laws P) : AtRow P 40470 124416 :=
  makeRow L 40470 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H]
    ⟨123070,0⟩ ⟨586265,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06477 {P : Nat → Prop} (L : Laws P) : AtRow P 81942 124416 :=
  makeRow L 81942 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨249184,0⟩ ⟨464308,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06478 {P : Nat → Prop} (L : Laws P) : AtRow P 42558 124416 :=
  makeRow L 42558 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨132976,0⟩ ⟨563540,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06479 {P : Nat → Prop} (L : Laws P) : AtRow P 84030 124416 :=
  makeRow L 84030 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨230240,0⟩ ⟨703508,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06480 {P : Nat → Prop} (L : Laws P) : AtRow P 21822 124416 :=
  makeRow L 21822 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨69913,0⟩ ⟨493556,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06481 {P : Nat → Prop} (L : Laws P) : AtRow P 104766 124416 :=
  makeRow L 104766 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨377588,0⟩ ⟨773492,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06482 {P : Nat → Prop} (L : Laws P) : AtRow P 52926 124416 :=
  makeRow L 52926 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨143065,0⟩ ⟨598532,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06483 {P : Nat → Prop} (L : Laws P) : AtRow P 94398 124416 :=
  makeRow L 94398 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨226814,0⟩ ⟨738500,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06484 {P : Nat → Prop} (L : Laws P) : AtRow P 66750 124416 :=
  makeRow L 66750 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨213845,0⟩ ⟨645188,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06485 {P : Nat → Prop} (L : Laws P) : AtRow P 108222 124416 :=
  makeRow L 108222 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨260029,0⟩ ⟨883301,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06486 {P : Nat → Prop} (L : Laws P) : AtRow P 14910 124416 :=
  makeRow L 14910 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨53741,0⟩ ⟨470228,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06487 {P : Nat → Prop} (L : Laws P) : AtRow P 56382 124416 :=
  makeRow L 56382 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨217001,0⟩ ⟨610196,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06488 {P : Nat → Prop} (L : Laws P) : AtRow P 97854 124416 :=
  makeRow L 97854 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨334768,0⟩ ⟨750164,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06489 {P : Nat → Prop} (L : Laws P) : AtRow P 35646 124416 :=
  makeRow L 35646 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨121951,0⟩ ⟨540212,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06490 {P : Nat → Prop} (L : Laws P) : AtRow P 77118 124416 :=
  makeRow L 77118 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨247060,0⟩ ⟨680180,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06491 {P : Nat → Prop} (L : Laws P) : AtRow P 118590 124416 :=
  makeRow L 118590 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨320558,0⟩ ⟨820148,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06492 {P : Nat → Prop} (L : Laws P) : AtRow P 39102 124416 :=
  makeRow L 39102 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨89183,0⟩ ⟨551876,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06493 {P : Nat → Prop} (L : Laws P) : AtRow P 80574 124416 :=
  makeRow L 80574 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨165578,0⟩ ⟨691844,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06494 {P : Nat → Prop} (L : Laws P) : AtRow P 122046 124416 :=
  makeRow L 122046 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨390992,0⟩ ⟨831812,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06495 {P : Nat → Prop} (L : Laws P) : AtRow P 47166 124416 :=
  makeRow L 47166 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨161362,0⟩ ⟨488609,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06496 {P : Nat → Prop} (L : Laws P) : AtRow P 26430 124416 :=
  makeRow L 26430 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨95260,0⟩ ⟨429560,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06497 {P : Nat → Prop} (L : Laws P) : AtRow P 109374 124416 :=
  makeRow L 109374 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨399574,0⟩ ⟨665756,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06498 {P : Nat → Prop} (L : Laws P) : AtRow P 16062 124416 :=
  makeRow L 16062 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨57893,0⟩ ⟨533381,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06499 {P : Nat → Prop} (L : Laws P) : AtRow P 57534 124416 :=
  makeRow L 57534 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨207361,0⟩ ⟨690845,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06500 {P : Nat → Prop} (L : Laws P) : AtRow P 99006 124416 :=
  makeRow L 99006 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨225806,0⟩ ⟨848309,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06501 {P : Nat → Prop} (L : Laws P) : AtRow P 71358 124416 :=
  makeRow L 71358 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨260693,0⟩ ⟨743333,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06502 {P : Nat → Prop} (L : Laws P) : AtRow P 102462 124416 :=
  makeRow L 102462 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨369284,0⟩ ⟨646073,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06503 {P : Nat → Prop} (L : Laws P) : AtRow P 44862 124416 :=
  makeRow L 44862 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨161690,0⟩ ⟨571316,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06504 {P : Nat → Prop} (L : Laws P) : AtRow P 65598 124416 :=
  makeRow L 65598 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨213022,0⟩ ⟨541097,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06505 {P : Nat → Prop} (L : Laws P) : AtRow P 34494 124416 :=
  makeRow L 34494 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨82882,0⟩ ⟨603365,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06506 {P : Nat → Prop} (L : Laws P) : AtRow P 117438 124416 :=
  makeRow L 117438 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨317444,0⟩ ⟨918293,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06507 {P : Nat → Prop} (L : Laws P) : AtRow P 6846 124416 :=
  makeRow L 6846 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨26353,0⟩ ⟨498389,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06508 {P : Nat → Prop} (L : Laws P) : AtRow P 100158 124416 :=
  makeRow L 100158 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨243938,0⟩ ⟨852683,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06509 {P : Nat → Prop} (L : Laws P) : AtRow P 37950 124416 :=
  makeRow L 37950 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨148055,0⟩ ⟨616487,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06510 {P : Nat → Prop} (L : Laws P) : AtRow P 93246 124416 :=
  makeRow L 93246 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨319003,0⟩ ⟨826439,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06511 {P : Nat → Prop} (L : Laws P) : AtRow P 20670 124416 :=
  makeRow L 20670 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨49667,0⟩ ⟨550877,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06512 {P : Nat → Prop} (L : Laws P) : AtRow P 62142 124416 :=
  makeRow L 62142 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨170269,0⟩ ⟨708341,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06513 {P : Nat → Prop} (L : Laws P) : AtRow P 4350 124416 :=
  makeRow L 4350 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨9293,0⟩ ⟨434589,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06514 {P : Nat → Prop} (L : Laws P) : AtRow P 87294 124416 :=
  makeRow L 87294 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨186440,0⟩ ⟨714525,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06515 {P : Nat → Prop} (L : Laws P) : AtRow P 86718 124416 :=
  makeRow L 86718 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨296671,0⟩ ⟨801653,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06516 {P : Nat → Prop} (L : Laws P) : AtRow P 71166 124416 :=
  makeRow L 71166 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨216415,0⟩ ⟨495070,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06517 {P : Nat → Prop} (L : Laws P) : AtRow P 105150 124416 :=
  makeRow L 105150 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨230747,0⟩ ⟨871637,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06518 {P : Nat → Prop} (L : Laws P) : AtRow P 36030 124416 :=
  makeRow L 36030 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨115430,0⟩ ⟨609197,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06519 {P : Nat → Prop} (L : Laws P) : AtRow P 77502 124416 :=
  makeRow L 77502 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨198857,0⟩ ⟨766661,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06520 {P : Nat → Prop} (L : Laws P) : AtRow P 118974 124416 :=
  makeRow L 118974 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨285863,0⟩ ⟨924125,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06521 {P : Nat → Prop} (L : Laws P) : AtRow P 8382 124416 :=
  makeRow L 8382 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨30214,0⟩ ⟨504221,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06522 {P : Nat → Prop} (L : Laws P) : AtRow P 91326 124416 :=
  makeRow L 91326 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨292577,0⟩ ⟨819149,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06523 {P : Nat → Prop} (L : Laws P) : AtRow P 96510 124416 :=
  makeRow L 96510 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H]
    ⟨206123,0⟩ ⟨785518,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06524 {P : Nat → Prop} (L : Laws P) : AtRow P 34302 124416 :=
  makeRow L 34302 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H]
    ⟨83546,0⟩ ⟨564334,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06525 {P : Nat → Prop} (L : Laws P) : AtRow P 20478 124416 :=
  makeRow L 20478 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨42085,0⟩ ⟨412611,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06526 {P : Nat → Prop} (L : Laws P) : AtRow P 103422 124416 :=
  makeRow L 103422 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨331328,0⟩ ⟨648807,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06527 {P : Nat → Prop} (L : Laws P) : AtRow P 43302 124416 :=
  makeRow L 43302 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨104045,0⟩ ⟨447251,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06528 {P : Nat → Prop} (L : Laws P) : AtRow P 45894 124416 :=
  makeRow L 45894 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨165409,0⟩ ⟨510933,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06529 {P : Nat → Prop} (L : Laws P) : AtRow P 14790 124416 :=
  makeRow L 14790 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨37951,0⟩ ⟨469823,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06530 {P : Nat → Prop} (L : Laws P) : AtRow P 82182 124416 :=
  makeRow L 82182 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨222145,0⟩ ⟨413198,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06531 {P : Nat → Prop} (L : Laws P) : AtRow P 123654 124416 :=
  makeRow L 123654 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨285868,0⟩ ⟨496142,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06532 {P : Nat → Prop} (L : Laws P) : AtRow P 93702 124416 :=
  makeRow L 93702 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨320564,0⟩ ⟨828170,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06533 {P : Nat → Prop} (L : Laws P) : AtRow P 31494 124416 :=
  makeRow L 31494 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨85133,0⟩ ⟨591974,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06534 {P : Nat → Prop} (L : Laws P) : AtRow P 24582 124416 :=
  makeRow L 24582 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨74756,0⟩ ⟨502871,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06535 {P : Nat → Prop} (L : Laws P) : AtRow P 66054 124416 :=
  makeRow L 66054 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨211615,0⟩ ⟨723194,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06536 {P : Nat → Prop} (L : Laws P) : AtRow P 107526 124416 :=
  makeRow L 107526 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨387535,0⟩ ⟨880658,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06537 {P : Nat → Prop} (L : Laws P) : AtRow P 100614 124416 :=
  makeRow L 100614 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨217820,0⟩ ⟨854414,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06538 {P : Nat → Prop} (L : Laws P) : AtRow P 5574 124416 :=
  makeRow L 5574 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨21457,0⟩ ⟨493559,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06539 {P : Nat → Prop} (L : Laws P) : AtRow P 47046 124416 :=
  makeRow L 47046 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨95378,0⟩ ⟨651023,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06540 {P : Nat → Prop} (L : Laws P) : AtRow P 88518 124416 :=
  makeRow L 88518 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨302828,0⟩ ⟨479104,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06541 {P : Nat → Prop} (L : Laws P) : AtRow P 26310 124416 :=
  makeRow L 26310 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨85441,0⟩ ⟨339136,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06542 {P : Nat → Prop} (L : Laws P) : AtRow P 67782 124416 :=
  makeRow L 67782 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨220114,0⟩ ⟨729755,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06543 {P : Nat → Prop} (L : Laws P) : AtRow P 109254 124416 :=
  makeRow L 109254 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨295322,0⟩ ⟨887219,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06544 {P : Nat → Prop} (L : Laws P) : AtRow P 78150 124416 :=
  makeRow L 78150 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨200519,0⟩ ⟨769121,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06545 {P : Nat → Prop} (L : Laws P) : AtRow P 119622 124416 :=
  makeRow L 119622 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨363766,0⟩ ⟨549088,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06546 {P : Nat → Prop} (L : Laws P) : AtRow P 9030 124416 :=
  makeRow L 9030 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨34759,0⟩ ⟨450383,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06547 {P : Nat → Prop} (L : Laws P) : AtRow P 40134 124416 :=
  makeRow L 40134 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨96433,0⟩ ⟨555359,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06548 {P : Nat → Prop} (L : Laws P) : AtRow P 81606 124416 :=
  makeRow L 81606 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨220588,0⟩ ⟨782243,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06549 {P : Nat → Prop} (L : Laws P) : AtRow P 123078 124416 :=
  makeRow L 123078 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨266452,0⟩ ⟨939707,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06550 {P : Nat → Prop} (L : Laws P) : AtRow P 2982 124416 :=
  makeRow L 2982 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨8729,0⟩ ⟨452974,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06551 {P : Nat → Prop} (L : Laws P) : AtRow P 47910 124416 :=
  makeRow L 47910 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨172675,0⟩ ⟨581603,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06552 {P : Nat → Prop} (L : Laws P) : AtRow P 16806 124416 :=
  makeRow L 16806 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨43124,0⟩ ⟨476627,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06553 {P : Nat → Prop} (L : Laws P) : AtRow P 30630 124416 :=
  makeRow L 30630 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨88418,0⟩ ⟨413459,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06554 {P : Nat → Prop} (L : Laws P) : AtRow P 62886 124416 :=
  makeRow L 62886 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨201466,0⟩ ⟨632147,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06555 {P : Nat → Prop} (L : Laws P) : AtRow P 76710 124416 :=
  makeRow L 76710 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨276472,0⟩ ⟨678803,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06556 {P : Nat → Prop} (L : Laws P) : AtRow P 118182 124416 :=
  makeRow L 118182 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨378613,0⟩ ⟨818771,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06557 {P : Nat → Prop} (L : Laws P) : AtRow P 7590 124416 :=
  makeRow L 7590 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨24319,0⟩ ⟨445523,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06558 {P : Nat → Prop} (L : Laws P) : AtRow P 49062 124416 :=
  makeRow L 49062 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨176827,0⟩ ⟨585491,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06559 {P : Nat → Prop} (L : Laws P) : AtRow P 38694 124416 :=
  makeRow L 38694 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨139460,0⟩ ⟨550499,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06560 {P : Nat → Prop} (L : Laws P) : AtRow P 80166 124416 :=
  makeRow L 80166 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨288928,0⟩ ⟨690467,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06561 {P : Nat → Prop} (L : Laws P) : AtRow P 15366 124416 :=
  makeRow L 15366 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨59144,0⟩ ⟨398054,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06562 {P : Nat → Prop} (L : Laws P) : AtRow P 56838 124416 :=
  makeRow L 56838 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨136568,0⟩ ⟨516152,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06563 {P : Nat → Prop} (L : Laws P) : AtRow P 77574 124416 :=
  makeRow L 77574 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨279586,0⟩ ⟨575201,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06564 {P : Nat → Prop} (L : Laws P) : AtRow P 119046 124416 :=
  makeRow L 119046 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨362014,0⟩ ⟨693299,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06565 {P : Nat → Prop} (L : Laws P) : AtRow P 91398 124416 :=
  makeRow L 91398 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨208454,0⟩ ⟨728375,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06566 {P : Nat → Prop} (L : Laws P) : AtRow P 29190 124416 :=
  makeRow L 29190 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨93517,0⟩ ⟨518423,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06567 {P : Nat → Prop} (L : Laws P) : AtRow P 24006 124416 :=
  makeRow L 24006 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨73004,0⟩ ⟨500927,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06568 {P : Nat → Prop} (L : Laws P) : AtRow P 55110 124416 :=
  makeRow L 55110 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨132416,0⟩ ⟨538581,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06569 {P : Nat → Prop} (L : Laws P) : AtRow P 68934 124416 :=
  makeRow L 68934 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨186335,0⟩ ⟨580053,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06570 {P : Nat → Prop} (L : Laws P) : AtRow P 58566 124416 :=
  makeRow L 58566 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨135397,0⟩ ⟨617567,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06571 {P : Nat → Prop} (L : Laws P) : AtRow P 100038 124416 :=
  makeRow L 100038 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨274100,0⟩ ⟨757535,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06572 {P : Nat → Prop} (L : Laws P) : AtRow P 120774 124416 :=
  makeRow L 120774 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨326461,0⟩ ⟨827519,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06573 {P : Nat → Prop} (L : Laws P) : AtRow P 10182 124416 :=
  makeRow L 10182 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨34837,0⟩ ⟨454271,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06574 {P : Nat → Prop} (L : Laws P) : AtRow P 51654 124416 :=
  makeRow L 51654 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨170030,0⟩ ⟨594239,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06575 {P : Nat → Prop} (L : Laws P) : AtRow P 93126 124416 :=
  makeRow L 93126 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨226811,0⟩ ⟨734207,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06576 {P : Nat → Prop} (L : Laws P) : AtRow P 30918 124416 :=
  makeRow L 30918 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨83576,0⟩ ⟨524255,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06577 {P : Nat → Prop} (L : Laws P) : AtRow P 72390 124416 :=
  makeRow L 72390 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨247654,0⟩ ⟨664223,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06578 {P : Nat → Prop} (L : Laws P) : AtRow P 113862 124416 :=
  makeRow L 113862 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨273580,0⟩ ⟨804191,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06579 {P : Nat → Prop} (L : Laws P) : AtRow P 41286 124416 :=
  makeRow L 41286 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨150833,0⟩ ⟨559247,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06580 {P : Nat → Prop} (L : Laws P) : AtRow P 124230 124416 :=
  makeRow L 124230 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨447737,0⟩ ⟨839183,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06581 {P : Nat → Prop} (L : Laws P) : AtRow P 115158 124416 :=
  makeRow L 115158 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨233461,0⟩ ⟨682227,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06582 {P : Nat → Prop} (L : Laws P) : AtRow P 87510 124416 :=
  makeRow L 87510 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨280352,0⟩ ⟨804661,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06583 {P : Nat → Prop} (L : Laws P) : AtRow P 6294 124416 :=
  makeRow L 6294 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨19144,0⟩ ⟨441149,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06584 {P : Nat → Prop} (L : Laws P) : AtRow P 58134 124416 :=
  makeRow L 58134 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨139682,0⟩ ⟨462082,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06585 {P : Nat → Prop} (L : Laws P) : AtRow P 99606 124416 :=
  makeRow L 99606 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨227174,0⟩ ⟨567058,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06586 {P : Nat → Prop} (L : Laws P) : AtRow P 20118 124416 :=
  makeRow L 20118 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨64454,0⟩ ⟨548782,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06587 {P : Nat → Prop} (L : Laws P) : AtRow P 61590 124416 :=
  makeRow L 61590 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨177784,0⟩ ⟨706246,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06588 {P : Nat → Prop} (L : Laws P) : AtRow P 103062 124416 :=
  makeRow L 103062 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨247631,0⟩ ⟨767741,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06589 {P : Nat → Prop} (L : Laws P) : AtRow P 12054 124416 :=
  makeRow L 12054 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨38620,0⟩ ⟨518163,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06590 {P : Nat → Prop} (L : Laws P) : AtRow P 53526 124416 :=
  makeRow L 53526 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨139214,0⟩ ⟨675627,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06591 {P : Nat → Prop} (L : Laws P) : AtRow P 94998 124416 :=
  makeRow L 94998 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨243748,0⟩ ⟨833091,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06592 {P : Nat → Prop} (L : Laws P) : AtRow P 112278 124416 :=
  makeRow L 112278 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨359699,0⟩ ⟨898702,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06593 {P : Nat → Prop} (L : Laws P) : AtRow P 69078 124416 :=
  makeRow L 69078 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨221303,0⟩ ⟨326523,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06594 {P : Nat → Prop} (L : Laws P) : AtRow P 110550 124416 :=
  makeRow L 110550 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨398434,0⟩ ⟨396507,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06595 {P : Nat → Prop} (L : Laws P) : AtRow P 124374 124416 :=
  makeRow L 124374 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨398450,0⟩ ⟨944629,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06596 {P : Nat → Prop} (L : Laws P) : AtRow P 11286 124416 :=
  makeRow L 11286 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨43441,0⟩ ⟨343498,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06597 {P : Nat → Prop} (L : Laws P) : AtRow P 52758 124416 :=
  makeRow L 52758 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨192742,0⟩ ⟨672712,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06598 {P : Nat → Prop} (L : Laws P) : AtRow P 94230 124416 :=
  makeRow L 94230 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨318697,0⟩ ⟨655941,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06599 {P : Nat → Prop} (L : Laws P) : AtRow P 32022 124416 :=
  makeRow L 32022 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨123248,0⟩ ⟨469317,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06600 {P : Nat → Prop} (L : Laws P) : AtRow P 73494 124416 :=
  makeRow L 73494 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨235450,0⟩ ⟨500962,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06601 {P : Nat → Prop} (L : Laws P) : AtRow P 35478 124416 :=
  makeRow L 35478 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨136549,0⟩ ⟨607102,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06602 {P : Nat → Prop} (L : Laws P) : AtRow P 45270 124416 :=
  makeRow L 45270 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨91778,0⟩ ⟨644281,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06603 {P : Nat → Prop} (L : Laws P) : AtRow P 86742 124416 :=
  makeRow L 86742 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨185261,0⟩ ⟨801745,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06604 {P : Nat → Prop} (L : Laws P) : AtRow P 107478 124416 :=
  makeRow L 107478 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨326837,0⟩ ⟨880477,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06605 {P : Nat → Prop} (L : Laws P) : AtRow P 17622 124416 :=
  makeRow L 17622 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨56458,0⟩ ⟨319588,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06606 {P : Nat → Prop} (L : Laws P) : AtRow P 79830 124416 :=
  makeRow L 79830 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨287717,0⟩ ⟨459556,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06607 {P : Nat → Prop} (L : Laws P) : AtRow P 2070 124416 :=
  makeRow L 2070 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨4199,0⟩ ⟨284596,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06608 {P : Nat → Prop} (L : Laws P) : AtRow P 85014 124416 :=
  makeRow L 85014 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨327197,0⟩ ⟨795183,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06609 {P : Nat → Prop} (L : Laws P) : AtRow P 22806 124416 :=
  makeRow L 22806 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨54799,0⟩ ⟨558987,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06610 {P : Nat → Prop} (L : Laws P) : AtRow P 64278 124416 :=
  makeRow L 64278 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨173750,0⟩ ⟨424564,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06611 {P : Nat → Prop} (L : Laws P) : AtRow P 105750 124416 :=
  makeRow L 105750 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨214388,0⟩ ⟨873915,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06612 {P : Nat → Prop} (L : Laws P) : AtRow P 12438 124416 :=
  makeRow L 12438 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨48529,0⟩ ⟨519621,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06613 {P : Nat → Prop} (L : Laws P) : AtRow P 95382 124416 :=
  makeRow L 95382 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨290054,0⟩ ⟨494548,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06614 {P : Nat → Prop} (L : Laws P) : AtRow P 15894 124416 :=
  makeRow L 15894 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨62011,0⟩ ⟨532744,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06615 {P : Nat → Prop} (L : Laws P) : AtRow P 57366 124416 :=
  makeRow L 57366 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨206755,0⟩ ⟨690207,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06616 {P : Nat → Prop} (L : Laws P) : AtRow P 78102 124416 :=
  makeRow L 78102 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨281489,0⟩ ⟨683501,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06617 {P : Nat → Prop} (L : Laws P) : AtRow P 119574 124416 :=
  makeRow L 119574 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨430957,0⟩ ⟨926403,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06618 {P : Nat → Prop} (L : Laws P) : AtRow P 8982 124416 :=
  makeRow L 8982 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨21584,0⟩ ⟨450221,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06619 {P : Nat → Prop} (L : Laws P) : AtRow P 50454 124416 :=
  makeRow L 50454 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨155525,0⟩ ⟨590189,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06620 {P : Nat → Prop} (L : Laws P) : AtRow P 91926 124416 :=
  makeRow L 91926 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨294499,0⟩ ⟨730157,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06621 {P : Nat → Prop} (L : Laws P) : AtRow P 29718 124416 :=
  makeRow L 29718 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨107110,0⟩ ⟨346804,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06622 {P : Nat → Prop} (L : Laws P) : AtRow P 71190 124416 :=
  makeRow L 71190 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨273992,0⟩ ⟨440116,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06623 {P : Nat → Prop} (L : Laws P) : AtRow P 112662 124416 :=
  makeRow L 112662 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨365854,0⟩ ⟨533428,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06624 {P : Nat → Prop} (L : Laws P) : AtRow P 40086 124416 :=
  makeRow L 40086 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨131953,0⟩ ⟨624598,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06625 {P : Nat → Prop} (L : Laws P) : AtRow P 123030 124416 :=
  makeRow L 123030 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨399523,0⟩ ⟨939526,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06626 {P : Nat → Prop} (L : Laws P) : AtRow P 42966 124416 :=
  makeRow L 42966 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨87107,0⟩ ⟨564917,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06627 {P : Nat → Prop} (L : Laws P) : AtRow P 49878 124416 :=
  makeRow L 49878 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨106529,0⟩ ⟨588245,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06628 {P : Nat → Prop} (L : Laws P) : AtRow P 70614 124416 :=
  makeRow L 70614 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨167735,0⟩ ⟨658229,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06629 {P : Nat → Prop} (L : Laws P) : AtRow P 3222 124416 :=
  makeRow L 3222 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨9802,0⟩ ⟨430781,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06630 {P : Nat → Prop} (L : Laws P) : AtRow P 13590 124416 :=
  makeRow L 13590 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨52309,0⟩ ⟨465773,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06631 {P : Nat → Prop} (L : Laws P) : AtRow P 55062 124416 :=
  makeRow L 55062 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨176401,0⟩ ⟨605741,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06632 {P : Nat → Prop} (L : Laws P) : AtRow P 96534 124416 :=
  makeRow L 96534 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨231946,0⟩ ⟨745709,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06633 {P : Nat → Prop} (L : Laws P) : AtRow P 34326 124416 :=
  makeRow L 34326 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨92788,0⟩ ⟨535757,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06634 {P : Nat → Prop} (L : Laws P) : AtRow P 75798 124416 :=
  makeRow L 75798 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨291727,0⟩ ⟨675725,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06635 {P : Nat → Prop} (L : Laws P) : AtRow P 117270 124416 :=
  makeRow L 117270 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨451339,0⟩ ⟨815693,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06636 {P : Nat → Prop} (L : Laws P) : AtRow P 6678 124416 :=
  makeRow L 6678 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨20311,0⟩ ⟨442445,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06637 {P : Nat → Prop} (L : Laws P) : AtRow P 89622 124416 :=
  makeRow L 89622 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨327415,0⟩ ⟨722381,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06638 {P : Nat → Prop} (L : Laws P) : AtRow P 27414 124416 :=
  makeRow L 27414 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨83368,0⟩ ⟨512429,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06639 {P : Nat → Prop} (L : Laws P) : AtRow P 68886 124416 :=
  makeRow L 68886 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨251662,0⟩ ⟨652397,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06640 {P : Nat → Prop} (L : Laws P) : AtRow P 99990 124416 :=
  makeRow L 99990 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨320333,0⟩ ⟨757373,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06641 {P : Nat → Prop} (L : Laws P) : AtRow P 30870 124416 :=
  makeRow L 30870 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨111262,0⟩ ⟨524093,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06642 {P : Nat → Prop} (L : Laws P) : AtRow P 72342 124416 :=
  makeRow L 72342 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨158752,0⟩ ⟨664061,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06643 {P : Nat → Prop} (L : Laws P) : AtRow P 20934 124416 :=
  makeRow L 20934 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨58937,0⟩ ⟨413909,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06644 {P : Nat → Prop} (L : Laws P) : AtRow P 10566 124416 :=
  makeRow L 10566 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨34315,0⟩ ⟨404949,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06645 {P : Nat → Prop} (L : Laws P) : AtRow P 93510 124416 :=
  makeRow L 93510 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨303661,0⟩ ⟨620581,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06646 {P : Nat → Prop} (L : Laws P) : AtRow P 24390 124416 :=
  makeRow L 24390 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨49448,0⟩ ⟨423751,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06647 {P : Nat → Prop} (L : Laws P) : AtRow P 65862 124416 :=
  makeRow L 65862 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨203018,0⟩ ⟨541849,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06648 {P : Nat → Prop} (L : Laws P) : AtRow P 107334 124416 :=
  makeRow L 107334 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨330853,0⟩ ⟨659947,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06649 {P : Nat → Prop} (L : Laws P) : AtRow P 96966 124416 :=
  makeRow L 96966 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨248797,0⟩ ⟨699679,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06650 {P : Nat → Prop} (L : Laws P) : AtRow P 34758 124416 :=
  makeRow L 34758 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨133777,0⟩ ⟨503071,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06651 {P : Nat → Prop} (L : Laws P) : AtRow P 7110 124416 :=
  makeRow L 7110 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨15395,0⟩ ⟨374543,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06652 {P : Nat → Prop} (L : Laws P) : AtRow P 90054 124416 :=
  makeRow L 90054 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨292438,0⟩ ⟨508375,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06653 {P : Nat → Prop} (L : Laws P) : AtRow P 27846 124416 :=
  makeRow L 27846 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨100363,0⟩ ⟨360919,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06654 {P : Nat → Prop} (L : Laws P) : AtRow P 69318 124416 :=
  makeRow L 69318 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨192521,0⟩ ⟨653855,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06655 {P : Nat → Prop} (L : Laws P) : AtRow P 38214 124416 :=
  makeRow L 38214 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨130736,0⟩ ⟨463117,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06656 {P : Nat → Prop} (L : Laws P) : AtRow P 79686 124416 :=
  makeRow L 79686 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨191465,0⟩ ⟨581215,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06657 {P : Nat → Prop} (L : Laws P) : AtRow P 121158 124416 :=
  makeRow L 121158 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨327499,0⟩ ⟨699313,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06658 {P : Nat → Prop} (L : Laws P) : AtRow P 12294 124416 :=
  makeRow L 12294 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨24926,0⟩ ⟨324055,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06659 {P : Nat → Prop} (L : Laws P) : AtRow P 95238 124416 :=
  makeRow L 95238 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨228832,0⟩ ⟨625502,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06660 {P : Nat → Prop} (L : Laws P) : AtRow P 33030 124416 :=
  makeRow L 33030 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨127127,0⟩ ⟨448355,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06661 {P : Nat → Prop} (L : Laws P) : AtRow P 74502 124416 :=
  makeRow L 74502 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨226559,0⟩ ⟨566453,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06662 {P : Nat → Prop} (L : Laws P) : AtRow P 46854 124416 :=
  makeRow L 46854 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨168869,0⟩ ⟨487721,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06663 {P : Nat → Prop} (L : Laws P) : AtRow P 88326 124416 :=
  makeRow L 88326 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨242011,0⟩ ⟨605819,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06664 {P : Nat → Prop} (L : Laws P) : AtRow P 26118 124416 :=
  makeRow L 26118 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨79427,0⟩ ⟨428672,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06665 {P : Nat → Prop} (L : Laws P) : AtRow P 109062 124416 :=
  makeRow L 109062 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨349396,0⟩ ⟨664868,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06666 {P : Nat → Prop} (L : Laws P) : AtRow P 19206 124416 :=
  makeRow L 19206 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨39470,0⟩ ⟨453919,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06667 {P : Nat → Prop} (L : Laws P) : AtRow P 60678 124416 :=
  makeRow L 60678 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨138391,0⟩ ⟨527087,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06668 {P : Nat → Prop} (L : Laws P) : AtRow P 102150 124416 :=
  makeRow L 102150 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨248789,0⟩ ⟨645185,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06669 {P : Nat → Prop} (L : Laws P) : AtRow P 39942 124416 :=
  makeRow L 39942 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨136648,0⟩ ⟨468038,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06670 {P : Nat → Prop} (L : Laws P) : AtRow P 81414 124416 :=
  makeRow L 81414 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨195617,0⟩ ⟨650527,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06671 {P : Nat → Prop} (L : Laws P) : AtRow P 122886 124416 :=
  makeRow L 122886 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨332170,0⟩ ⟨704234,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06672 {P : Nat → Prop} (L : Laws P) : AtRow P 104742 124416 :=
  makeRow L 104742 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨238888,0⟩ ⟨724255,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06673 {P : Nat → Prop} (L : Laws P) : AtRow P 73638 124416 :=
  makeRow L 73638 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨149288,0⟩ ⟨625951,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06674 {P : Nat → Prop} (L : Laws P) : AtRow P 4518 124416 :=
  makeRow L 4518 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨9784,0⟩ ⟨305623,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06675 {P : Nat → Prop} (L : Laws P) : AtRow P 87462 124416 :=
  makeRow L 87462 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨280198,0⟩ ⟨603358,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06676 {P : Nat → Prop} (L : Laws P) : AtRow P 35622 124416 :=
  makeRow L 35622 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨108328,0⟩ ⟨379351,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06677 {P : Nat → Prop} (L : Laws P) : AtRow P 77094 124416 :=
  makeRow L 77094 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨246983,0⟩ ⟨680099,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06678 {P : Nat → Prop} (L : Laws P) : AtRow P 22950 124416 :=
  makeRow L 22950 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨55145,0⟩ ⟨497363,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06679 {P : Nat → Prop} (L : Laws P) : AtRow P 64422 124416 :=
  makeRow L 64422 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨174139,0⟩ ⟨671427,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06680 {P : Nat → Prop} (L : Laws P) : AtRow P 105894 124416 :=
  makeRow L 105894 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨339247,0⟩ ⟨690933,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06681 {P : Nat → Prop} (L : Laws P) : AtRow P 95526 124416 :=
  makeRow L 95526 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨306032,0⟩ ⟨782019,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06682 {P : Nat → Prop} (L : Laws P) : AtRow P 109350 124416 :=
  makeRow L 109350 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨374096,0⟩ ⟨887583,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06683 {P : Nat → Prop} (L : Laws P) : AtRow P 11718 124416 :=
  makeRow L 11718 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨23758,0⟩ ⟨516887,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06684 {P : Nat → Prop} (L : Laws P) : AtRow P 73926 124416 :=
  makeRow L 73926 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨213392,0⟩ ⟨753083,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06685 {P : Nat → Prop} (L : Laws P) : AtRow P 4806 124416 :=
  makeRow L 4806 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨15611,0⟩ ⟨490643,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06686 {P : Nat → Prop} (L : Laws P) : AtRow P 46278 124416 :=
  makeRow L 46278 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨166793,0⟩ ⟨576095,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06687 {P : Nat → Prop} (L : Laws P) : AtRow P 87750 124416 :=
  makeRow L 87750 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨266845,0⟩ ⟨754371,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06688 {P : Nat → Prop} (L : Laws P) : AtRow P 15174 124416 :=
  makeRow L 15174 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨34610,0⟩ ⟨471119,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06689 {P : Nat → Prop} (L : Laws P) : AtRow P 56646 124416 :=
  makeRow L 56646 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨172622,0⟩ ⟨643779,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06690 {P : Nat → Prop} (L : Laws P) : AtRow P 98118 124416 :=
  makeRow L 98118 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨283222,0⟩ ⟨844937,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06691 {P : Nat → Prop} (L : Laws P) : AtRow P 111942 124416 :=
  makeRow L 111942 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨323125,0⟩ ⟨797711,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06692 {P : Nat → Prop} (L : Laws P) : AtRow P 18630 124416 :=
  makeRow L 18630 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨60502,0⟩ ⟨482783,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06693 {P : Nat → Prop} (L : Laws P) : AtRow P 80838 124416 :=
  makeRow L 80838 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨207416,0⟩ ⟨692735,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06694 {P : Nat → Prop} (L : Laws P) : AtRow P 122310 124416 :=
  makeRow L 122310 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨459109,0⟩ ⟨702593,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06695 {P : Nat → Prop} (L : Laws P) : AtRow P 3078 124416 :=
  makeRow L 3078 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨9364,0⟩ ⟨430295,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06696 {P : Nat → Prop} (L : Laws P) : AtRow P 44550 124416 :=
  makeRow L 44550 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨96449,0⟩ ⟨481159,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06697 {P : Nat → Prop} (L : Laws P) : AtRow P 65286 124416 :=
  makeRow L 65286 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨156866,0⟩ ⟨640247,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06698 {P : Nat → Prop} (L : Laws P) : AtRow P 51462 124416 :=
  makeRow L 51462 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨195809,0⟩ ⟨667790,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06699 {P : Nat → Prop} (L : Laws P) : AtRow P 92934 124416 :=
  makeRow L 92934 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨317936,0⟩ ⟨733559,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06700 {P : Nat → Prop} (L : Laws P) : AtRow P 30726 124416 :=
  makeRow L 30726 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨83057,0⟩ ⟨523607,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06701 {P : Nat → Prop} (L : Laws P) : AtRow P 113670 124416 :=
  makeRow L 113670 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨246085,0⟩ ⟨903986,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06702 {P : Nat → Prop} (L : Laws P) : AtRow P 42246 124416 :=
  makeRow L 42246 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨96353,0⟩ ⟨333326,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06703 {P : Nat → Prop} (L : Laws P) : AtRow P 83718 124416 :=
  makeRow L 83718 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨226297,0⟩ ⟨416270,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06704 {P : Nat → Prop} (L : Laws P) : AtRow P 21510 124416 :=
  makeRow L 21510 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨51685,0⟩ ⟨291854,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06705 {P : Nat → Prop} (L : Laws P) : AtRow P 104454 124416 :=
  makeRow L 104454 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨326368,0⟩ ⟨457742,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06706 {P : Nat → Prop} (L : Laws P) : AtRow P 14598 124416 :=
  makeRow L 14598 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨44395,0⟩ ⟨469175,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06707 {P : Nat → Prop} (L : Laws P) : AtRow P 56070 124416 :=
  makeRow L 56070 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨202084,0⟩ ⟨609143,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06708 {P : Nat → Prop} (L : Laws P) : AtRow P 97542 124416 :=
  makeRow L 97542 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨371137,0⟩ ⟨749111,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06709 {P : Nat → Prop} (L : Laws P) : AtRow P 35334 124416 :=
  makeRow L 35334 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨113200,0⟩ ⟨319502,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06710 {P : Nat → Prop} (L : Laws P) : AtRow P 76806 124416 :=
  makeRow L 76806 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨276818,0⟩ ⟨402446,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06711 {P : Nat → Prop} (L : Laws P) : AtRow P 118278 124416 :=
  makeRow L 118278 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨426286,0⟩ ⟨485390,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06712 {P : Nat → Prop} (L : Laws P) : AtRow P 2502 124416 :=
  makeRow L 2502 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨8240,0⟩ ⟨285568,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06713 {P : Nat → Prop} (L : Laws P) : AtRow P 43974 124416 :=
  makeRow L 43974 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨100294,0⟩ ⟨378880,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06714 {P : Nat → Prop} (L : Laws P) : AtRow P 64710 124416 :=
  makeRow L 64710 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨155482,0⟩ ⟨425536,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06715 {P : Nat → Prop} (L : Laws P) : AtRow P 106182 124416 :=
  makeRow L 106182 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨387913,0⟩ ⟨518848,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06716 {P : Nat → Prop} (L : Laws P) : AtRow P 33606 124416 :=
  makeRow L 33606 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨103592,0⟩ ⟨355552,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06717 {P : Nat → Prop} (L : Laws P) : AtRow P 75078 124416 :=
  makeRow L 75078 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨270590,0⟩ ⟨448864,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06718 {P : Nat → Prop} (L : Laws P) : AtRow P 5958 124416 :=
  makeRow L 5958 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨14318,0⟩ ⟨260750,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06719 {P : Nat → Prop} (L : Laws P) : AtRow P 88902 124416 :=
  makeRow L 88902 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨228107,0⟩ ⟨426638,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06720 {P : Nat → Prop} (L : Laws P) : AtRow P 57798 124416 :=
  makeRow L 57798 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨158366,0⟩ ⟨364430,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06721 {P : Nat → Prop} (L : Laws P) : AtRow P 99270 124416 :=
  makeRow L 99270 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨258185,0⟩ ⟨447374,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06722 {P : Nat → Prop} (L : Laws P) : AtRow P 37062 124416 :=
  makeRow L 37062 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨96395,0⟩ ⟨322958,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06723 {P : Nat → Prop} (L : Laws P) : AtRow P 120006 124416 :=
  makeRow L 120006 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨243289,0⟩ ⟨488846,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06724 {P : Nat → Prop} (L : Laws P) : AtRow P 9414 124416 :=
  makeRow L 9414 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨28631,0⟩ ⟨267662,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06725 {P : Nat → Prop} (L : Laws P) : AtRow P 50886 124416 :=
  makeRow L 50886 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨110165,0⟩ ⟨350606,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06726 {P : Nat → Prop} (L : Laws P) : AtRow P 92358 124416 :=
  makeRow L 92358 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨280858,0⟩ ⟨433550,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06727 {P : Nat → Prop} (L : Laws P) : AtRow P 30150 124416 :=
  makeRow L 30150 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨116042,0⟩ ⟨309134,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06728 {P : Nat → Prop} (L : Laws P) : AtRow P 71622 124416 :=
  makeRow L 71622 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨217801,0⟩ ⟨392078,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06729 {P : Nat → Prop} (L : Laws P) : AtRow P 113094 124416 :=
  makeRow L 113094 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨413164,0⟩ ⟨475022,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06730 {P : Nat → Prop} (L : Laws P) : AtRow P 44838 124416 :=
  makeRow L 44838 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨102265,0⟩ ⟨380824,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06731 {P : Nat → Prop} (L : Laws P) : AtRow P 86310 124416 :=
  makeRow L 86310 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨332185,0⟩ ⟨421454,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06732 {P : Nat → Prop} (L : Laws P) : AtRow P 13734 124416 :=
  makeRow L 13734 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨44002,0⟩ ⟨310840,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06733 {P : Nat → Prop} (L : Laws P) : AtRow P 55206 124416 :=
  makeRow L 55206 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨141650,0⟩ ⟨359246,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06734 {P : Nat → Prop} (L : Laws P) : AtRow P 96678 124416 :=
  makeRow L 96678 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨232292,0⟩ ⟨442190,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06735 {P : Nat → Prop} (L : Laws P) : AtRow P 27558 124416 :=
  makeRow L 27558 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨99325,0⟩ ⟨303950,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06736 {P : Nat → Prop} (L : Laws P) : AtRow P 69030 124416 :=
  makeRow L 69030 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨221149,0⟩ ⟨386894,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06737 {P : Nat → Prop} (L : Laws P) : AtRow P 110502 124416 :=
  makeRow L 110502 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨265507,0⟩ ⟨469838,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06738 {P : Nat → Prop} (L : Laws P) : AtRow P 17190 124416 :=
  makeRow L 17190 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨47104,0⟩ ⟨283214,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06739 {P : Nat → Prop} (L : Laws P) : AtRow P 72486 124416 :=
  makeRow L 72486 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨220429,0⟩ ⟨590709,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06740 {P : Nat → Prop} (L : Laws P) : AtRow P 41382 124416 :=
  makeRow L 41382 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨127561,0⟩ ⟨373048,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06741 {P : Nat → Prop} (L : Laws P) : AtRow P 82854 124416 :=
  makeRow L 82854 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨179372,0⟩ ⟨466360,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06742 {P : Nat → Prop} (L : Laws P) : AtRow P 93438 124416 :=
  makeRow L 93438 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨199562,0⟩ ⟨490174,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06743 {P : Nat → Prop} (L : Laws P) : AtRow P 31230 124416 :=
  makeRow L 31230 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨106844,0⟩ ⟨350206,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06744 {P : Nat → Prop} (L : Laws P) : AtRow P 3582 124416 :=
  makeRow L 3582 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨9686,0⟩ ⟨485995,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06745 {P : Nat → Prop} (L : Laws P) : AtRow P 45054 124416 :=
  makeRow L 45054 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨173404,0⟩ ⟨643459,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06746 {P : Nat → Prop} (L : Laws P) : AtRow P 65790 124416 :=
  makeRow L 65790 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨140513,0⟩ ⟨722191,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06747 {P : Nat → Prop} (L : Laws P) : AtRow P 107262 124416 :=
  makeRow L 107262 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨343630,0⟩ ⟨879655,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06748 {P : Nat → Prop} (L : Laws P) : AtRow P 17406 124416 :=
  makeRow L 17406 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨55766,0⟩ ⟨403863,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06749 {P : Nat → Prop} (L : Laws P) : AtRow P 58878 124416 :=
  makeRow L 58878 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨179048,0⟩ ⟨521961,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06750 {P : Nat → Prop} (L : Laws P) : AtRow P 100350 124416 :=
  makeRow L 100350 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨241115,0⟩ ⟨640059,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06751 {P : Nat → Prop} (L : Laws P) : AtRow P 38142 124416 :=
  makeRow L 38142 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨81464,0⟩ ⟨365758,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06752 {P : Nat → Prop} (L : Laws P) : AtRow P 79614 124416 :=
  makeRow L 79614 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨286939,0⟩ ⟨459070,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06753 {P : Nat → Prop} (L : Laws P) : AtRow P 121086 124416 :=
  makeRow L 121086 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨258611,0⟩ ⟨552382,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06754 {P : Nat → Prop} (L : Laws P) : AtRow P 1854 124416 :=
  makeRow L 1854 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨5015,0⟩ ⟨479435,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06755 {P : Nat → Prop} (L : Laws P) : AtRow P 43326 124416 :=
  makeRow L 43326 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨140698,0⟩ ⟨636899,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06756 {P : Nat → Prop} (L : Laws P) : AtRow P 84798 124416 :=
  makeRow L 84798 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨326365,0⟩ ⟨794363,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06757 {P : Nat → Prop} (L : Laws P) : AtRow P 22590 124416 :=
  makeRow L 22590 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨65210,0⟩ ⟨558167,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06758 {P : Nat → Prop} (L : Laws P) : AtRow P 64062 124416 :=
  makeRow L 64062 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨230888,0⟩ ⟨715631,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06759 {P : Nat → Prop} (L : Laws P) : AtRow P 105534 124416 :=
  makeRow L 105534 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨342707,0⟩ ⟨873095,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06760 {P : Nat → Prop} (L : Laws P) : AtRow P 32958 124416 :=
  makeRow L 32958 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨112756,0⟩ ⟨597533,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06761 {P : Nat → Prop} (L : Laws P) : AtRow P 74430 124416 :=
  makeRow L 74430 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨268255,0⟩ ⟨754997,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06762 {P : Nat → Prop} (L : Laws P) : AtRow P 115902 124416 :=
  makeRow L 115902 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨371309,0⟩ ⟨912461,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06763 {P : Nat → Prop} (L : Laws P) : AtRow P 46782 124416 :=
  makeRow L 46782 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨168610,0⟩ ⟨650021,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06764 {P : Nat → Prop} (L : Laws P) : AtRow P 88254 124416 :=
  makeRow L 88254 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨254750,0⟩ ⟨807485,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06765 {P : Nat → Prop} (L : Laws P) : AtRow P 15678 124416 :=
  makeRow L 15678 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨50230,0⟩ ⟨315214,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06766 {P : Nat → Prop} (L : Laws P) : AtRow P 77886 124416 :=
  makeRow L 77886 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨210533,0⟩ ⟨455182,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06767 {P : Nat → Prop} (L : Laws P) : AtRow P 50238 124416 :=
  makeRow L 50238 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨135799,0⟩ ⟨663143,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06768 {P : Nat → Prop} (L : Laws P) : AtRow P 91710 124416 :=
  makeRow L 91710 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨352967,0⟩ ⟨820607,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06769 {P : Nat → Prop} (L : Laws P) : AtRow P 19134 124416 :=
  makeRow L 19134 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨43642,0⟩ ⟨545045,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06770 {P : Nat → Prop} (L : Laws P) : AtRow P 60606 124416 :=
  makeRow L 60606 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨194162,0⟩ ⟨702509,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06771 {P : Nat → Prop} (L : Laws P) : AtRow P 1278 124416 :=
  makeRow L 1278 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨2732,0⟩ ⟨424220,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06772 {P : Nat → Prop} (L : Laws P) : AtRow P 42750 124416 :=
  makeRow L 42750 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨102719,0⟩ ⟨376126,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06773 {P : Nat → Prop} (L : Laws P) : AtRow P 84222 124416 :=
  makeRow L 84222 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨179879,0⟩ ⟨704156,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06774 {P : Nat → Prop} (L : Laws P) : AtRow P 22014 124416 :=
  makeRow L 22014 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨84731,0⟩ ⟨555979,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06775 {P : Nat → Prop} (L : Laws P) : AtRow P 63486 124416 :=
  makeRow L 63486 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨193061,0⟩ ⟨634172,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06776 {P : Nat → Prop} (L : Laws P) : AtRow P 118782 124416 :=
  makeRow L 118782 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨390991,0⟩ ⟨648531,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06777 {P : Nat → Prop} (L : Laws P) : AtRow P 8190 124416 :=
  makeRow L 8190 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨29522,0⟩ ⟨353619,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06778 {P : Nat → Prop} (L : Laws P) : AtRow P 49662 124416 :=
  makeRow L 49662 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨143354,0⟩ ⟨464211,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06779 {P : Nat → Prop} (L : Laws P) : AtRow P 28926 124416 :=
  makeRow L 28926 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨61781,0⟩ ⟨517532,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06780 {P : Nat → Prop} (L : Laws P) : AtRow P 23742 124416 :=
  makeRow L 23742 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨76064,0⟩ ⟨562541,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06781 {P : Nat → Prop} (L : Laws P) : AtRow P 106686 124416 :=
  makeRow L 106686 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨384508,0⟩ ⟨877469,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06782 {P : Nat → Prop} (L : Laws P) : AtRow P 6462 124416 :=
  makeRow L 6462 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨23294,0⟩ ⟨496931,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06783 {P : Nat → Prop} (L : Laws P) : AtRow P 47934 124416 :=
  makeRow L 47934 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨145768,0⟩ ⟨654395,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06784 {P : Nat → Prop} (L : Laws P) : AtRow P 89406 124416 :=
  makeRow L 89406 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨286426,0⟩ ⟨811859,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06785 {P : Nat → Prop} (L : Laws P) : AtRow P 27198 124416 :=
  makeRow L 27198 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨93050,0⟩ ⟨575663,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06786 {P : Nat → Prop} (L : Laws P) : AtRow P 68670 124416 :=
  makeRow L 68670 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨222998,0⟩ ⟨733127,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06787 {P : Nat → Prop} (L : Laws P) : AtRow P 110142 124416 :=
  makeRow L 110142 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨223292,0⟩ ⟨890591,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06788 {P : Nat → Prop} (L : Laws P) : AtRow P 37566 124416 :=
  makeRow L 37566 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨82439,0⟩ ⟨615029,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06789 {P : Nat → Prop} (L : Laws P) : AtRow P 79038 124416 :=
  makeRow L 79038 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨253211,0⟩ ⟨772493,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06790 {P : Nat → Prop} (L : Laws P) : AtRow P 120510 124416 :=
  makeRow L 120510 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨325748,0⟩ ⟨929957,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06791 {P : Nat → Prop} (L : Laws P) : AtRow P 9918 124416 :=
  makeRow L 9918 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨23833,0⟩ ⟨510053,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06792 {P : Nat → Prop} (L : Laws P) : AtRow P 14526 124416 :=
  makeRow L 14526 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨39268,0⟩ ⟨527549,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06793 {P : Nat → Prop} (L : Laws P) : AtRow P 97470 124416 :=
  makeRow L 97470 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨312260,0⟩ ⟨842477,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06794 {P : Nat → Prop} (L : Laws P) : AtRow P 28350 124416 :=
  makeRow L 28350 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨69050,0⟩ ⟨580037,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06795 {P : Nat → Prop} (L : Laws P) : AtRow P 111294 124416 :=
  makeRow L 111294 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨380747,0⟩ ⟨894965,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06796 {P : Nat → Prop} (L : Laws P) : AtRow P 40446 124416 :=
  makeRow L 40446 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨97183,0⟩ ⟨417309,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06797 {P : Nat → Prop} (L : Laws P) : AtRow P 24214 124416 :=
  makeRow L 24214 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨77576,0⟩ ⟨564334,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06798 {P : Nat → Prop} (L : Laws P) : AtRow P 65686 124416 :=
  makeRow L 65686 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨236741,0⟩ ⟨721798,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06799 {P : Nat → Prop} (L : Laws P) : AtRow P 6934 124416 :=
  makeRow L 6934 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨24995,0⟩ ⟨443309,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06800 {P : Nat → Prop} (L : Laws P) : AtRow P 48406 124416 :=
  makeRow L 48406 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨130847,0⟩ ⟨583277,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06801 {P : Nat → Prop} (L : Laws P) : AtRow P 27670 124416 :=
  makeRow L 27670 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨63110,0⟩ ⟨513293,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06802 {P : Nat → Prop} (L : Laws P) : AtRow P 69142 124416 :=
  makeRow L 69142 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨236542,0⟩ ⟨653261,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06803 {P : Nat → Prop} (L : Laws P) : AtRow P 110614 124416 :=
  makeRow L 110614 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨252280,0⟩ ⟨793229,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06804 {P : Nat → Prop} (L : Laws P) : AtRow P 79510 124416 :=
  makeRow L 79510 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨254723,0⟩ ⟨774286,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06805 {P : Nat → Prop} (L : Laws P) : AtRow P 120982 124416 :=
  makeRow L 120982 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨471979,0⟩ ⟨931750,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06806 {P : Nat → Prop} (L : Laws P) : AtRow P 1750 124416 :=
  makeRow L 1750 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨3740,0⟩ ⟨425813,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06807 {P : Nat → Prop} (L : Laws P) : AtRow P 43222 124416 :=
  makeRow L 43222 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨103853,0⟩ ⟨477377,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06808 {P : Nat → Prop} (L : Laws P) : AtRow P 84694 124416 :=
  makeRow L 84694 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨180887,0⟩ ⟨529312,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06809 {P : Nat → Prop} (L : Laws P) : AtRow P 63958 124416 :=
  makeRow L 63958 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨129664,0⟩ ⟨635765,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06810 {P : Nat → Prop} (L : Laws P) : AtRow P 105430 124416 :=
  makeRow L 105430 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨379981,0⟩ ⟨775733,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06811 {P : Nat → Prop} (L : Laws P) : AtRow P 8662 124416 :=
  makeRow L 8662 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨31223,0⟩ ⟨449141,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06812 {P : Nat → Prop} (L : Laws P) : AtRow P 50134 124416 :=
  makeRow L 50134 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨135518,0⟩ ⟨589109,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06813 {P : Nat → Prop} (L : Laws P) : AtRow P 53014 124416 :=
  makeRow L 53014 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨169840,0⟩ ⟨598829,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06814 {P : Nat → Prop} (L : Laws P) : AtRow P 115222 124416 :=
  makeRow L 115222 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨399562,0⟩ ⟨808781,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06815 {P : Nat → Prop} (L : Laws P) : AtRow P 4630 124416 :=
  makeRow L 4630 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨16691,0⟩ ⟨435533,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06816 {P : Nat → Prop} (L : Laws P) : AtRow P 87574 124416 :=
  makeRow L 87574 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨319933,0⟩ ⟨715469,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06817 {P : Nat → Prop} (L : Laws P) : AtRow P 25366 124416 :=
  makeRow L 25366 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨60950,0⟩ ⟨505517,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06818 {P : Nat → Prop} (L : Laws P) : AtRow P 66838 124416 :=
  makeRow L 66838 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨244181,0⟩ ⟨645485,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06819 {P : Nat → Prop} (L : Laws P) : AtRow P 64966 124416 :=
  makeRow L 64966 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨131707,0⟩ ⟨639167,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06820 {P : Nat → Prop} (L : Laws P) : AtRow P 16582 124416 :=
  makeRow L 16582 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨44825,0⟩ ⟨375997,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06821 {P : Nat → Prop} (L : Laws P) : AtRow P 58054 124416 :=
  makeRow L 58054 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨223436,0⟩ ⟨486589,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06822 {P : Nat → Prop} (L : Laws P) : AtRow P 78790 124416 :=
  makeRow L 78790 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨179699,0⟩ ⟨541885,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06823 {P : Nat → Prop} (L : Laws P) : AtRow P 120262 124416 :=
  makeRow L 120262 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨296896,0⟩ ⟨929015,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06824 {P : Nat → Prop} (L : Laws P) : AtRow P 92614 124416 :=
  makeRow L 92614 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    ⟨338345,0⟩ ⟨824041,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06825 {P : Nat → Prop} (L : Laws P) : AtRow P 30406 124416 :=
  makeRow L 30406 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    ⟨112601,0⟩ ⟨587845,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06826 {P : Nat → Prop} (L : Laws P) : AtRow P 454 124416 :=
  makeRow L 454 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1067,0⟩ ⟨280960,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06827 {P : Nat → Prop} (L : Laws P) : AtRow P 41926 124416 :=
  makeRow L 41926 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨151108,0⟩ ⟨499029,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06828 {P : Nat → Prop} (L : Laws P) : AtRow P 83398 124416 :=
  makeRow L 83398 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨308834,0⟩ ⟨701375,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06829 {P : Nat → Prop} (L : Laws P) : AtRow P 21190 124416 :=
  makeRow L 21190 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨64441,0⟩ ⟨491423,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06830 {P : Nat → Prop} (L : Laws P) : AtRow P 62662 124416 :=
  makeRow L 62662 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨225842,0⟩ ⟨420928,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06831 {P : Nat → Prop} (L : Laws P) : AtRow P 104134 124416 :=
  makeRow L 104134 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨300587,0⟩ ⟨685653,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06832 {P : Nat → Prop} (L : Laws P) : AtRow P 31558 124416 :=
  makeRow L 31558 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨82079,0⟩ ⟨350944,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06833 {P : Nat → Prop} (L : Laws P) : AtRow P 73030 124416 :=
  makeRow L 73030 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨225113,0⟩ ⟨592341,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06834 {P : Nat → Prop} (L : Laws P) : AtRow P 114502 124416 :=
  makeRow L 114502 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨391721,0⟩ ⟨806351,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06835 {P : Nat → Prop} (L : Laws P) : AtRow P 90310 124416 :=
  makeRow L 90310 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨200885,0⟩ ⟨429453,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06836 {P : Nat → Prop} (L : Laws P) : AtRow P 28102 124416 :=
  makeRow L 28102 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨86627,0⟩ ⟨305037,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06837 {P : Nat → Prop} (L : Laws P) : AtRow P 69574 124416 :=
  makeRow L 69574 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨150622,0⟩ ⟨654719,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06838 {P : Nat → Prop} (L : Laws P) : AtRow P 100678 124416 :=
  makeRow L 100678 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨344428,0⟩ ⟨266779,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06839 {P : Nat → Prop} (L : Laws P) : AtRow P 12550 124416 :=
  makeRow L 12550 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨32204,0⟩ ⟨273933,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06840 {P : Nat → Prop} (L : Laws P) : AtRow P 54022 124416 :=
  makeRow L 54022 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨184816,0⟩ ⟨508133,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06841 {P : Nat → Prop} (L : Laws P) : AtRow P 74758 124416 :=
  makeRow L 74758 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨269437,0⟩ ⟨398349,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06842 {P : Nat → Prop} (L : Laws P) : AtRow P 116230 124416 :=
  makeRow L 116230 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨235634,0⟩ ⟨685280,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06843 {P : Nat → Prop} (L : Laws P) : AtRow P 5638 124416 :=
  makeRow L 5638 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨20324,0⟩ ⟨438935,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06844 {P : Nat → Prop} (L : Laws P) : AtRow P 47110 124416 :=
  makeRow L 47110 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨163369,0⟩ ⟨488450,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06845 {P : Nat → Prop} (L : Laws P) : AtRow P 88582 124416 :=
  makeRow L 88582 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨283786,0⟩ ⟨638997,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06846 {P : Nat → Prop} (L : Laws P) : AtRow P 26374 124416 :=
  makeRow L 26374 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨85649,0⟩ ⟨452373,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06847 {P : Nat → Prop} (L : Laws P) : AtRow P 67846 124416 :=
  makeRow L 67846 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨261122,0⟩ ⟨648887,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06848 {P : Nat → Prop} (L : Laws P) : AtRow P 109318 124416 :=
  makeRow L 109318 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨295495,0⟩ ⟨665597,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06849 {P : Nat → Prop} (L : Laws P) : AtRow P 108454 124416 :=
  makeRow L 108454 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H]
    [.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨264142,0⟩ ⟨663135,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06850 {P : Nat → Prop} (L : Laws P) : AtRow P 28966 124416 :=
  makeRow L 28966 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨89290,0⟩ ⟨517667,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06851 {P : Nat → Prop} (L : Laws P) : AtRow P 18598 124416 :=
  makeRow L 18598 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨37706,0⟩ ⟨407257,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06852 {P : Nat → Prop} (L : Laws P) : AtRow P 60070 124416 :=
  makeRow L 60070 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨205507,0⟩ ⟨622643,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06853 {P : Nat → Prop} (L : Laws P) : AtRow P 101542 124416 :=
  makeRow L 101542 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨347384,0⟩ ⟨643453,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06854 {P : Nat → Prop} (L : Laws P) : AtRow P 39334 124416 :=
  makeRow L 39334 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨94511,0⟩ ⟨327502,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06855 {P : Nat → Prop} (L : Laws P) : AtRow P 80806 124416 :=
  makeRow L 80806 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨166055,0⟩ ⟨410446,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06856 {P : Nat → Prop} (L : Laws P) : AtRow P 122278 124416 :=
  makeRow L 122278 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨391735,0⟩ ⟨832595,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06857 {P : Nat → Prop} (L : Laws P) : AtRow P 2470 124416 :=
  makeRow L 2470 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨6680,0⟩ ⟨481773,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06858 {P : Nat → Prop} (L : Laws P) : AtRow P 64678 124416 :=
  makeRow L 64678 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨165953,0⟩ ⟨538477,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06859 {P : Nat → Prop} (L : Laws P) : AtRow P 16294 124416 :=
  makeRow L 16294 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨58729,0⟩ ⟨534261,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06860 {P : Nat → Prop} (L : Laws P) : AtRow P 99238 124416 :=
  makeRow L 99238 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨241697,0⟩ ⟨849189,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06861 {P : Nat → Prop} (L : Laws P) : AtRow P 37030 124416 :=
  makeRow L 37030 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨100097,0⟩ ⟨459745,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06862 {P : Nat → Prop} (L : Laws P) : AtRow P 78502 124416 :=
  makeRow L 78502 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨212198,0⟩ ⟨577843,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06863 {P : Nat → Prop} (L : Laws P) : AtRow P 9382 124416 :=
  makeRow L 9382 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨20314,0⟩ ⟨381013,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06864 {P : Nat → Prop} (L : Laws P) : AtRow P 92326 124416 :=
  makeRow L 92326 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨332753,0⟩ ⟨617209,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06865 {P : Nat → Prop} (L : Laws P) : AtRow P 30118 124416 :=
  makeRow L 30118 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨96490,0⟩ ⟨586749,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06866 {P : Nat → Prop} (L : Laws P) : AtRow P 71590 124416 :=
  makeRow L 71590 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨145136,0⟩ ⟨744213,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06867 {P : Nat → Prop} (L : Laws P) : AtRow P 22342 124416 :=
  makeRow L 22342 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨53684,0⟩ ⟨495311,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06868 {P : Nat → Prop} (L : Laws P) : AtRow P 105286 124416 :=
  makeRow L 105286 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨320171,0⟩ ⟨689109,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06869 {P : Nat → Prop} (L : Laws P) : AtRow P 53446 124416 :=
  makeRow L 53446 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨162529,0⟩ ⟨600287,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06870 {P : Nat → Prop} (L : Laws P) : AtRow P 115654 124416 :=
  makeRow L 115654 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨281678,0⟩ ⟨810239,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06871 {P : Nat → Prop} (L : Laws P) : AtRow P 44806 124416 :=
  makeRow L 44806 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨161488,0⟩ ⟨481889,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06872 {P : Nat → Prop} (L : Laws P) : AtRow P 86278 124416 :=
  makeRow L 86278 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨295165,0⟩ ⟨599987,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06873 {P : Nat → Prop} (L : Laws P) : AtRow P 24070 124416 :=
  makeRow L 24070 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨57836,0⟩ ⟨422840,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06874 {P : Nat → Prop} (L : Laws P) : AtRow P 107014 124416 :=
  makeRow L 107014 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨342835,0⟩ ⟨659036,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06875 {P : Nat → Prop} (L : Laws P) : AtRow P 17158 124416 :=
  makeRow L 17158 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨46382,0⟩ ⟨403157,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06876 {P : Nat → Prop} (L : Laws P) : AtRow P 100102 124416 :=
  makeRow L 100102 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨260348,0⟩ ⟨639353,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06877 {P : Nat → Prop} (L : Laws P) : AtRow P 79366 124416 :=
  makeRow L 79366 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨181013,0⟩ ⟨580304,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06878 {P : Nat → Prop} (L : Laws P) : AtRow P 10246 124416 :=
  makeRow L 10246 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨22184,0⟩ ⟨383474,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06879 {P : Nat → Prop} (L : Laws P) : AtRow P 51718 124416 :=
  makeRow L 51718 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨165688,0⟩ ⟨501572,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06880 {P : Nat → Prop} (L : Laws P) : AtRow P 72454 124416 :=
  makeRow L 72454 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨261133,0⟩ ⟨560621,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06881 {P : Nat → Prop} (L : Laws P) : AtRow P 113926 124416 :=
  makeRow L 113926 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨230963,0⟩ ⟨678719,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06882 {P : Nat → Prop} (L : Laws P) : AtRow P 52798 124416 :=
  makeRow L 52798 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨192889,0⟩ ⟨531645,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06883 {P : Nat → Prop} (L : Laws P) : AtRow P 94270 124416 :=
  makeRow L 94270 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨241880,0⟩ ⟨830327,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06884 {P : Nat → Prop} (L : Laws P) : AtRow P 32062 124416 :=
  makeRow L 32062 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨102718,0⟩ ⟨594131,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06885 {P : Nat → Prop} (L : Laws P) : AtRow P 115006 124416 :=
  makeRow L 115006 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨276329,0⟩ ⟨718269,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06886 {P : Nat → Prop} (L : Laws P) : AtRow P 54526 124416 :=
  makeRow L 54526 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨116456,0⟩ ⟨402621,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06887 {P : Nat → Prop} (L : Laws P) : AtRow P 95998 124416 :=
  makeRow L 95998 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨345988,0⟩ ⟨627667,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06888 {P : Nat → Prop} (L : Laws P) : AtRow P 116734 124416 :=
  makeRow L 116734 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨280481,0⟩ ⟨542589,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06889 {P : Nat → Prop} (L : Laws P) : AtRow P 15358 124416 :=
  makeRow L 15358 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨49205,0⟩ ⟨471740,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06890 {P : Nat → Prop} (L : Laws P) : AtRow P 56830 124416 :=
  makeRow L 56830 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨136549,0⟩ ⟨688171,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06891 {P : Nat → Prop} (L : Laws P) : AtRow P 77566 124416 :=
  makeRow L 77566 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨235877,0⟩ ⟨681692,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06892 {P : Nat → Prop} (L : Laws P) : AtRow P 48190 124416 :=
  makeRow L 48190 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨185473,0⟩ ⟨655367,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06893 {P : Nat → Prop} (L : Laws P) : AtRow P 89662 124416 :=
  makeRow L 89662 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨323152,0⟩ ⟨812831,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06894 {P : Nat → Prop} (L : Laws P) : AtRow P 27454 124416 :=
  makeRow L 27454 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨93926,0⟩ ⟨576635,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06895 {P : Nat → Prop} (L : Laws P) : AtRow P 30910 124416 :=
  makeRow L 30910 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨66920,0⟩ ⟨524228,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06896 {P : Nat → Prop} (L : Laws P) : AtRow P 72382 124416 :=
  makeRow L 72382 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨185720,0⟩ ⟨747221,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06897 {P : Nat → Prop} (L : Laws P) : AtRow P 113854 124416 :=
  makeRow L 113854 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨364748,0⟩ ⟨904685,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06898 {P : Nat → Prop} (L : Laws P) : AtRow P 20542 124416 :=
  makeRow L 20542 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨74039,0⟩ ⟨366927,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06899 {P : Nat → Prop} (L : Laws P) : AtRow P 62014 124416 :=
  makeRow L 62014 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨223507,0⟩ ⟨629204,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06900 {P : Nat → Prop} (L : Laws P) : AtRow P 103486 124416 :=
  makeRow L 103486 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨340642,0⟩ ⟨576879,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06901 {P : Nat → Prop} (L : Laws P) : AtRow P 33022 124416 :=
  makeRow L 33022 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨70529,0⟩ ⟨531357,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06902 {P : Nat → Prop} (L : Laws P) : AtRow P 74494 124416 :=
  makeRow L 74494 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨238654,0⟩ ⟨671325,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06903 {P : Nat → Prop} (L : Laws P) : AtRow P 60670 124416 :=
  makeRow L 60670 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨129578,0⟩ ⟨624669,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06904 {P : Nat → Prop} (L : Laws P) : AtRow P 32446 124416 :=
  makeRow L 32446 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨116942,0⟩ ⟨529413,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06905 {P : Nat → Prop} (L : Laws P) : AtRow P 73918 124416 :=
  makeRow L 73918 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨266410,0⟩ ⟨669381,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06906 {P : Nat → Prop} (L : Laws P) : AtRow P 115390 124416 :=
  makeRow L 115390 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨350897,0⟩ ⟨809349,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06907 {P : Nat → Prop} (L : Laws P) : AtRow P 46270 124416 :=
  makeRow L 46270 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨148235,0⟩ ⟨576069,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06908 {P : Nat → Prop} (L : Laws P) : AtRow P 87742 124416 :=
  makeRow L 87742 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨177881,0⟩ ⟨716037,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06909 {P : Nat → Prop} (L : Laws P) : AtRow P 56638 124416 :=
  makeRow L 56638 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨181450,0⟩ ⟨687443,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06910 {P : Nat → Prop} (L : Laws P) : AtRow P 118846 124416 :=
  makeRow L 118846 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨428333,0⟩ ⟨923639,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06911 {P : Nat → Prop} (L : Laws P) : AtRow P 8254 124416 :=
  makeRow L 8254 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨26146,0⟩ ⟨503735,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06912 {P : Nat → Prop} (L : Laws P) : AtRow P 49726 124416 :=
  makeRow L 49726 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨119480,0⟩ ⟨661199,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06913 {P : Nat → Prop} (L : Laws P) : AtRow P 70462 124416 :=
  makeRow L 70462 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨253954,0⟩ ⟨739931,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06914 {P : Nat → Prop} (L : Laws P) : AtRow P 111934 124416 :=
  makeRow L 111934 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨358597,0⟩ ⟨897395,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06915 {P : Nat → Prop} (L : Laws P) : AtRow P 60094 124416 :=
  makeRow L 60094 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨205589,0⟩ ⟨622725,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06916 {P : Nat → Prop} (L : Laws P) : AtRow P 101566 124416 :=
  makeRow L 101566 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨325382,0⟩ ⟨762693,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06917 {P : Nat → Prop} (L : Laws P) : AtRow P 44542 124416 :=
  makeRow L 44542 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨160537,0⟩ ⟨570237,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06918 {P : Nat → Prop} (L : Laws P) : AtRow P 86014 124416 :=
  makeRow L 86014 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨279320,0⟩ ⟨710205,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06919 {P : Nat → Prop} (L : Laws P) : AtRow P 23806 124416 :=
  makeRow L 23806 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨50846,0⟩ ⟨500253,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06920 {P : Nat → Prop} (L : Laws P) : AtRow P 65278 124416 :=
  makeRow L 65278 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨235271,0⟩ ⟨640221,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06921 {P : Nat → Prop} (L : Laws P) : AtRow P 16894 124416 :=
  makeRow L 16894 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨57800,0⟩ ⟨476925,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06922 {P : Nat → Prop} (L : Laws P) : AtRow P 58366 124416 :=
  makeRow L 58366 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨186986,0⟩ ⟨616893,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06923 {P : Nat → Prop} (L : Laws P) : AtRow P 99838 124416 :=
  makeRow L 99838 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨202403,0⟩ ⟨756861,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06924 {P : Nat → Prop} (L : Laws P) : AtRow P 79102 124416 :=
  makeRow L 79102 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨168944,0⟩ ⟨686877,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06925 {P : Nat → Prop} (L : Laws P) : AtRow P 120574 124416 :=
  makeRow L 120574 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨244441,0⟩ ⟨826845,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06926 {P : Nat → Prop} (L : Laws P) : AtRow P 9982 124416 :=
  makeRow L 9982 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨23987,0⟩ ⟨453597,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06927 {P : Nat → Prop} (L : Laws P) : AtRow P 51454 124416 :=
  makeRow L 51454 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨109895,0⟩ ⟨593565,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06928 {P : Nat → Prop} (L : Laws P) : AtRow P 92926 124416 :=
  makeRow L 92926 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨297703,0⟩ ⟨733533,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06929 {P : Nat → Prop} (L : Laws P) : AtRow P 30718 124416 :=
  makeRow L 30718 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨83036,0⟩ ⟨523581,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06930 {P : Nat → Prop} (L : Laws P) : AtRow P 72190 124416 :=
  makeRow L 72190 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨260182,0⟩ ⟨663549,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06931 {P : Nat → Prop} (L : Laws P) : AtRow P 113662 124416 :=
  makeRow L 113662 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨364133,0⟩ ⟨803517,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06932 {P : Nat → Prop} (L : Laws P) : AtRow P 42238 124416 :=
  makeRow L 42238 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨90212,0⟩ ⟨562461,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06933 {P : Nat → Prop} (L : Laws P) : AtRow P 83710 124416 :=
  makeRow L 83710 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨201134,0⟩ ⟨702429,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06934 {P : Nat → Prop} (L : Laws P) : AtRow P 21502 124416 :=
  makeRow L 21502 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨68888,0⟩ ⟨492477,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06935 {P : Nat → Prop} (L : Laws P) : AtRow P 104446 124416 :=
  makeRow L 104446 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨376435,0⟩ ⟨772413,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06936 {P : Nat → Prop} (L : Laws P) : AtRow P 14590 124416 :=
  makeRow L 14590 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨31163,0⟩ ⟨469149,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06937 {P : Nat → Prop} (L : Laws P) : AtRow P 97534 124416 :=
  makeRow L 97534 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨208310,0⟩ ⟨749085,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06938 {P : Nat → Prop} (L : Laws P) : AtRow P 35326 124416 :=
  makeRow L 35326 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨98116,0⟩ ⟨539133,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06939 {P : Nat → Prop} (L : Laws P) : AtRow P 76798 124416 :=
  makeRow L 76798 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨246035,0⟩ ⟨679101,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06940 {P : Nat → Prop} (L : Laws P) : AtRow P 7678 124416 :=
  makeRow L 7678 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨18451,0⟩ ⟨445821,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06941 {P : Nat → Prop} (L : Laws P) : AtRow P 49150 124416 :=
  makeRow L 49150 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨99644,0⟩ ⟨585789,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06942 {P : Nat → Prop} (L : Laws P) : AtRow P 90622 124416 :=
  makeRow L 90622 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨232520,0⟩ ⟨725757,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06943 {P : Nat → Prop} (L : Laws P) : AtRow P 28414 124416 :=
  makeRow L 28414 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨64807,0⟩ ⟨515805,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06944 {P : Nat → Prop} (L : Laws P) : AtRow P 69886 124416 :=
  makeRow L 69886 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨149261,0⟩ ⟨655773,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06945 {P : Nat → Prop} (L : Laws P) : AtRow P 111358 124416 :=
  makeRow L 111358 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨356752,0⟩ ⟨795741,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06946 {P : Nat → Prop} (L : Laws P) : AtRow P 64702 124416 :=
  makeRow L 64702 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨207284,0⟩ ⟨638277,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06947 {P : Nat → Prop} (L : Laws P) : AtRow P 106174 124416 :=
  makeRow L 106174 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨286997,0⟩ ⟨778245,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06948 {P : Nat → Prop} (L : Laws P) : AtRow P 12862 124416 :=
  makeRow L 12862 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨46360,0⟩ ⟨521231,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06949 {P : Nat → Prop} (L : Laws P) : AtRow P 54334 124416 :=
  makeRow L 54334 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨209119,0⟩ ⟨678695,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06950 {P : Nat → Prop} (L : Laws P) : AtRow P 33598 124416 :=
  makeRow L 33598 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨102173,0⟩ ⟨599963,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06951 {P : Nat → Prop} (L : Laws P) : AtRow P 75070 124416 :=
  makeRow L 75070 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨240499,0⟩ ⟨757427,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06952 {P : Nat → Prop} (L : Laws P) : AtRow P 116542 124416 :=
  makeRow L 116542 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨336404,0⟩ ⟨914891,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06953 {P : Nat → Prop} (L : Laws P) : AtRow P 88894 124416 :=
  makeRow L 88894 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨304115,0⟩ ⟨809915,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06954 {P : Nat → Prop} (L : Laws P) : AtRow P 26686 124416 :=
  makeRow L 26686 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨81154,0⟩ ⟨573719,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06955 {P : Nat → Prop} (L : Laws P) : AtRow P 68158 124416 :=
  makeRow L 68158 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨177269,0⟩ ⟨731183,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06956 {P : Nat → Prop} (L : Laws P) : AtRow P 119998 124416 :=
  makeRow L 119998 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨384431,0⟩ ⟨824901,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06957 {P : Nat → Prop} (L : Laws P) : AtRow P 50878 124416 :=
  makeRow L 50878 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨122248,0⟩ ⟨591621,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06958 {P : Nat → Prop} (L : Laws P) : AtRow P 92350 124416 :=
  makeRow L 92350 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨332840,0⟩ ⟨731589,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06959 {P : Nat → Prop} (L : Laws P) : AtRow P 19774 124416 :=
  makeRow L 19774 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨63352,0⟩ ⟨432573,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06960 {P : Nat → Prop} (L : Laws P) : AtRow P 81982 124416 :=
  makeRow L 81982 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨280469,0⟩ ⟨619197,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06961 {P : Nat → Prop} (L : Laws P) : AtRow P 982 124416 :=
  makeRow L 982 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨3364,0⟩ ⟨376197,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06962 {P : Nat → Prop} (L : Laws P) : AtRow P 42454 124416 :=
  makeRow L 42454 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨136010,0⟩ ⟨500613,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06963 {P : Nat → Prop} (L : Laws P) : AtRow P 83926 124416 :=
  makeRow L 83926 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨191413,0⟩ ⟨625029,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06964 {P : Nat → Prop} (L : Laws P) : AtRow P 21718 124416 :=
  makeRow L 21718 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨69580,0⟩ ⟨438405,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06965 {P : Nat → Prop} (L : Laws P) : AtRow P 63190 124416 :=
  makeRow L 63190 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨134960,0⟩ ⟨562821,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06966 {P : Nat → Prop} (L : Laws P) : AtRow P 104662 124416 :=
  makeRow L 104662 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨322618,0⟩ ⟨687237,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06967 {P : Nat → Prop} (L : Laws P) : AtRow P 14806 124416 :=
  makeRow L 14806 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨40025,0⟩ ⟨396459,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06968 {P : Nat → Prop} (L : Laws P) : AtRow P 56278 124416 :=
  makeRow L 56278 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨202834,0⟩ ⟨514557,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06969 {P : Nat → Prop} (L : Laws P) : AtRow P 97750 124416 :=
  makeRow L 97750 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨313157,0⟩ ⟨632655,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06970 {P : Nat → Prop} (L : Laws P) : AtRow P 35542 124416 :=
  makeRow L 35542 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨75911,0⟩ ⟨189581,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06971 {P : Nat → Prop} (L : Laws P) : AtRow P 13078 124416 :=
  makeRow L 13078 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨35354,0⟩ ⟨464045,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06972 {P : Nat → Prop} (L : Laws P) : AtRow P 54550 124416 :=
  makeRow L 54550 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨196606,0⟩ ⟨604013,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06973 {P : Nat → Prop} (L : Laws P) : AtRow P 75286 124416 :=
  makeRow L 75286 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨257561,0⟩ ⟨673997,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06974 {P : Nat → Prop} (L : Laws P) : AtRow P 116758 124416 :=
  makeRow L 116758 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨399439,0⟩ ⟨813965,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06975 {P : Nat → Prop} (L : Laws P) : AtRow P 6166 124416 :=
  makeRow L 6166 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨18754,0⟩ ⟨391749,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06976 {P : Nat → Prop} (L : Laws P) : AtRow P 47638 124416 :=
  makeRow L 47638 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨128771,0⟩ ⟨516165,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06977 {P : Nat → Prop} (L : Laws P) : AtRow P 89110 124416 :=
  makeRow L 89110 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨240872,0⟩ ⟨640581,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06978 {P : Nat → Prop} (L : Laws P) : AtRow P 26902 124416 :=
  makeRow L 26902 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨96961,0⟩ ⟨453957,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06979 {P : Nat → Prop} (L : Laws P) : AtRow P 68374 124416 :=
  makeRow L 68374 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨148025,0⟩ ⟨578373,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06980 {P : Nat → Prop} (L : Laws P) : AtRow P 109846 124416 :=
  makeRow L 109846 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨422767,0⟩ ⟨702789,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06981 {P : Nat → Prop} (L : Laws P) : AtRow P 16534 124416 :=
  makeRow L 16534 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨59594,0⟩ ⟨535174,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06982 {P : Nat → Prop} (L : Laws P) : AtRow P 58006 124416 :=
  makeRow L 58006 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨209062,0⟩ ⟨692638,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06983 {P : Nat → Prop} (L : Laws P) : AtRow P 99478 124416 :=
  makeRow L 99478 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨201673,0⟩ ⟨850102,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06984 {P : Nat → Prop} (L : Laws P) : AtRow P 30358 124416 :=
  makeRow L 30358 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨97259,0⟩ ⟨587662,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06985 {P : Nat → Prop} (L : Laws P) : AtRow P 71830 124416 :=
  makeRow L 71830 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨262418,0⟩ ⟨745126,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06986 {P : Nat → Prop} (L : Laws P) : AtRow P 113302 124416 :=
  makeRow L 113302 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨275950,0⟩ ⟨902590,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06987 {P : Nat → Prop} (L : Laws P) : AtRow P 19990 124416 :=
  makeRow L 19990 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨77990,0⟩ ⟨171149,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06988 {P : Nat → Prop} (L : Laws P) : AtRow P 61462 124416 :=
  makeRow L 61462 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨166138,0⟩ ⟨529319,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06989 {P : Nat → Prop} (L : Laws P) : AtRow P 102934 124416 :=
  makeRow L 102934 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨370985,0⟩ ⟨647417,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06990 {P : Nat → Prop} (L : Laws P) : AtRow P 40726 124416 :=
  makeRow L 40726 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨130474,0⟩ ⟨627027,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06991 {P : Nat → Prop} (L : Laws P) : AtRow P 82198 124416 :=
  makeRow L 82198 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨187472,0⟩ ⟨244877,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06992 {P : Nat → Prop} (L : Laws P) : AtRow P 123670 124416 :=
  makeRow L 123670 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨297146,0⟩ ⟨941955,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06993 {P : Nat → Prop} (L : Laws P) : AtRow P 93718 124416 :=
  makeRow L 93718 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨234523,0⟩ ⟨828231,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06994 {P : Nat → Prop} (L : Laws P) : AtRow P 3862 124416 :=
  makeRow L 3862 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨12376,0⟩ ⟨487059,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06995 {P : Nat → Prop} (L : Laws P) : AtRow P 45334 124416 :=
  makeRow L 45334 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨163391,0⟩ ⟨644523,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06996 {P : Nat → Prop} (L : Laws P) : AtRow P 47062 124416 :=
  makeRow L 47062 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨169619,0⟩ ⟨488313,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06997 {P : Nat → Prop} (L : Laws P) : AtRow P 11926 124416 :=
  makeRow L 11926 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨38210,0⟩ ⟨517678,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06998 {P : Nat → Prop} (L : Laws P) : AtRow P 94870 124416 :=
  makeRow L 94870 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨227948,0⟩ ⟨832606,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l06999 {P : Nat → Prop} (L : Laws P) : AtRow P 56854 124416 :=
  makeRow L 56854 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨164113,0⟩ ⟨516197,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07000 {P : Nat → Prop} (L : Laws P) : AtRow P 98326 124416 :=
  makeRow L 98326 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨224255,0⟩ ⟨751757,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07001 {P : Nat → Prop} (L : Laws P) : AtRow P 36118 124416 :=
  makeRow L 36118 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨83501,0⟩ ⟨541805,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07002 {P : Nat → Prop} (L : Laws P) : AtRow P 119062 124416 :=
  makeRow L 119062 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨257758,0⟩ ⟨821741,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07003 {P : Nat → Prop} (L : Laws P) : AtRow P 8470 124416 :=
  makeRow L 8470 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨28981,0⟩ ⟨354365,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07004 {P : Nat → Prop} (L : Laws P) : AtRow P 49942 124416 :=
  makeRow L 49942 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨119999,0⟩ ⟨662019,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07005 {P : Nat → Prop} (L : Laws P) : AtRow P 91414 124416 :=
  makeRow L 91414 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨285625,0⟩ ⟨819484,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07006 {P : Nat → Prop} (L : Laws P) : AtRow P 29206 124416 :=
  makeRow L 29206 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨99920,0⟩ ⟨583288,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07007 {P : Nat → Prop} (L : Laws P) : AtRow P 112150 124416 :=
  makeRow L 112150 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨369160,0⟩ ⟨898215,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07008 {P : Nat → Prop} (L : Laws P) : AtRow P 39574 124416 :=
  makeRow L 39574 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨154391,0⟩ ⟨622654,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07009 {P : Nat → Prop} (L : Laws P) : AtRow P 81046 124416 :=
  makeRow L 81046 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨222064,0⟩ ⟨780118,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07010 {P : Nat → Prop} (L : Laws P) : AtRow P 122518 124416 :=
  makeRow L 122518 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨392504,0⟩ ⟨937582,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07011 {P : Nat → Prop} (L : Laws P) : AtRow P 65494 124416 :=
  makeRow L 65494 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨157366,0⟩ ⟨540801,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07012 {P : Nat → Prop} (L : Laws P) : AtRow P 106966 124416 :=
  makeRow L 106966 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨385517,0⟩ ⟨658899,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07013 {P : Nat → Prop} (L : Laws P) : AtRow P 79318 124416 :=
  makeRow L 79318 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨254108,0⟩ ⟨580167,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07014 {P : Nat → Prop} (L : Laws P) : AtRow P 262 124416 :=
  makeRow L 262 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨901,0⟩ ⟨355043,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07015 {P : Nat → Prop} (L : Laws P) : AtRow P 41734 124416 :=
  makeRow L 41734 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨90352,0⟩ ⟨473141,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07016 {P : Nat → Prop} (L : Laws P) : AtRow P 83206 124416 :=
  makeRow L 83206 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨303976,0⟩ ⟨591239,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07017 {P : Nat → Prop} (L : Laws P) : AtRow P 20998 124416 :=
  makeRow L 20998 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨67273,0⟩ ⟨414092,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07018 {P : Nat → Prop} (L : Laws P) : AtRow P 103942 124416 :=
  makeRow L 103942 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨374618,0⟩ ⟨650288,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07019 {P : Nat → Prop} (L : Laws P) : AtRow P 14086 124416 :=
  makeRow L 14086 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨50771,0⟩ ⟨394409,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07020 {P : Nat → Prop} (L : Laws P) : AtRow P 55558 124416 :=
  makeRow L 55558 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨160372,0⟩ ⟨512507,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07021 {P : Nat → Prop} (L : Laws P) : AtRow P 76294 124416 :=
  makeRow L 76294 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨244420,0⟩ ⟨571556,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07022 {P : Nat → Prop} (L : Laws P) : AtRow P 7174 124416 :=
  makeRow L 7174 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨24547,0⟩ ⟨374726,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07023 {P : Nat → Prop} (L : Laws P) : AtRow P 69382 124416 :=
  makeRow L 69382 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨228385,0⟩ ⟨551873,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07024 {P : Nat → Prop} (L : Laws P) : AtRow P 84934 124416 :=
  makeRow L 84934 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨275812,0⟩ ⟨418702,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07025 {P : Nat → Prop} (L : Laws P) : AtRow P 22726 124416 :=
  makeRow L 22726 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨81910,0⟩ ⟨294286,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07026 {P : Nat → Prop} (L : Laws P) : AtRow P 116038 124416 :=
  makeRow L 116038 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨396976,0⟩ ⟨480910,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07027 {P : Nat → Prop} (L : Laws P) : AtRow P 88390 124416 :=
  makeRow L 88390 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨322915,0⟩ ⟨808001,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07028 {P : Nat → Prop} (L : Laws P) : AtRow P 57286 124416 :=
  makeRow L 57286 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨117722,0⟩ ⟨517427,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07029 {P : Nat → Prop} (L : Laws P) : AtRow P 98758 124416 :=
  makeRow L 98758 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨274285,0⟩ ⟨635525,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07030 {P : Nat → Prop} (L : Laws P) : AtRow P 36550 124416 :=
  makeRow L 36550 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨79129,0⟩ ⟨458378,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07031 {P : Nat → Prop} (L : Laws P) : AtRow P 119494 124416 :=
  makeRow L 119494 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨306599,0⟩ ⟨694574,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07032 {P : Nat → Prop} (L : Laws P) : AtRow P 44326 124416 :=
  makeRow L 44326 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨142007,0⟩ ⟨640695,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07033 {P : Nat → Prop} (L : Laws P) : AtRow P 85798 124416 :=
  makeRow L 85798 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨309226,0⟩ ⟨798159,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07034 {P : Nat → Prop} (L : Laws P) : AtRow P 13222 124416 :=
  makeRow L 13222 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨33928,0⟩ ⟨522597,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07035 {P : Nat → Prop} (L : Laws P) : AtRow P 54694 124416 :=
  makeRow L 54694 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨175222,0⟩ ⟨680061,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07036 {P : Nat → Prop} (L : Laws P) : AtRow P 75430 124416 :=
  makeRow L 75430 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨229381,0⟩ ⟨758793,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07037 {P : Nat → Prop} (L : Laws P) : AtRow P 116902 124416 :=
  makeRow L 116902 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨315995,0⟩ ⟨916257,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07038 {P : Nat → Prop} (L : Laws P) : AtRow P 6310 124416 :=
  makeRow L 6310 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨19720,0⟩ ⟨372266,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07039 {P : Nat → Prop} (L : Laws P) : AtRow P 47782 124416 :=
  makeRow L 47782 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨114809,0⟩ ⟨490364,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07040 {P : Nat → Prop} (L : Laws P) : AtRow P 61606 124416 :=
  makeRow L 61606 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨150044,0⟩ ⟨529730,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07041 {P : Nat → Prop} (L : Laws P) : AtRow P 21286 124416 :=
  makeRow L 21286 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨64733,0⟩ ⟨518055,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07042 {P : Nat → Prop} (L : Laws P) : AtRow P 104230 124416 :=
  makeRow L 104230 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨375656,0⟩ ⟨651107,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07043 {P : Nat → Prop} (L : Laws P) : AtRow P 10918 124416 :=
  makeRow L 10918 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨33205,0⟩ ⟨385388,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07044 {P : Nat → Prop} (L : Laws P) : AtRow P 52390 124416 :=
  makeRow L 52390 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨191398,0⟩ ⟨503486,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07045 {P : Nat → Prop} (L : Laws P) : AtRow P 18694 124416 :=
  makeRow L 18694 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨61538,0⟩ ⟨407531,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07046 {P : Nat → Prop} (L : Laws P) : AtRow P 60166 124416 :=
  makeRow L 60166 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨205835,0⟩ ⟨525629,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07047 {P : Nat → Prop} (L : Laws P) : AtRow P 80902 124416 :=
  makeRow L 80902 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨164014,0⟩ ⟨584678,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07048 {P : Nat → Prop} (L : Laws P) : AtRow P 122374 124416 :=
  makeRow L 122374 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨294032,0⟩ ⟨702776,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07049 {P : Nat → Prop} (L : Laws P) : AtRow P 106822 124416 :=
  makeRow L 106822 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨365447,0⟩ ⟨693717,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07050 {P : Nat → Prop} (L : Laws P) : AtRow P 13510 124416 :=
  makeRow L 13510 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨48695,0⟩ ⟨413781,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07051 {P : Nat → Prop} (L : Laws P) : AtRow P 75718 124416 :=
  makeRow L 75718 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨194279,0⟩ ⟨600405,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07052 {P : Nat → Prop} (L : Laws P) : AtRow P 20422 124416 :=
  makeRow L 20422 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨69869,0⟩ ⟨289678,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07053 {P : Nat → Prop} (L : Laws P) : AtRow P 61894 124416 :=
  makeRow L 61894 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨150745,0⟩ ⟨372622,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07054 {P : Nat → Prop} (L : Laws P) : AtRow P 103366 124416 :=
  makeRow L 103366 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨353624,0⟩ ⟨455566,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07055 {P : Nat → Prop} (L : Laws P) : AtRow P 41158 124416 :=
  makeRow L 41158 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨89105,0⟩ ⟨331150,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07056 {P : Nat → Prop} (L : Laws P) : AtRow P 82630 124416 :=
  makeRow L 82630 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨220811,0⟩ ⟨414094,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07057 {P : Nat → Prop} (L : Laws P) : AtRow P 124102 124416 :=
  makeRow L 124102 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨358225,0⟩ ⟨497038,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07058 {P : Nat → Prop} (L : Laws P) : AtRow P 838 124416 :=
  makeRow L 838 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨2552,0⟩ ⟨375765,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07059 {P : Nat → Prop} (L : Laws P) : AtRow P 42310 124416 :=
  makeRow L 42310 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H]
    ⟨152492,0⟩ ⟨444605,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07060 {P : Nat → Prop} (L : Laws P) : AtRow P 83782 124416 :=
  makeRow L 83782 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H]
    ⟨301960,0⟩ ⟨555197,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07061 {P : Nat → Prop} (L : Laws P) : AtRow P 11206 124416 :=
  makeRow L 11206 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨43133,0⟩ ⟨343295,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07062 {P : Nat → Prop} (L : Laws P) : AtRow P 52678 124416 :=
  makeRow L 52678 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨180218,0⟩ ⟨504305,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07063 {P : Nat → Prop} (L : Laws P) : AtRow P 94150 124416 :=
  makeRow L 94150 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨310559,0⟩ ⟨655701,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07064 {P : Nat → Prop} (L : Laws P) : AtRow P 31942 124416 :=
  makeRow L 31942 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨76750,0⟩ ⟨469077,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07065 {P : Nat → Prop} (L : Laws P) : AtRow P 73414 124416 :=
  makeRow L 73414 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨167438,0⟩ ⟨500759,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07066 {P : Nat → Prop} (L : Laws P) : AtRow P 114886 124416 :=
  makeRow L 114886 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨349364,0⟩ ⟨681452,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07067 {P : Nat → Prop} (L : Laws P) : AtRow P 66502 124416 :=
  makeRow L 66502 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨134821,0⟩ ⟨509117,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07068 {P : Nat → Prop} (L : Laws P) : AtRow P 107974 124416 :=
  makeRow L 107974 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨416431,0⟩ ⟨619709,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07069 {P : Nat → Prop} (L : Laws P) : AtRow P 111430 124416 :=
  makeRow L 111430 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨401605,0⟩ ⟨419283,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07070 {P : Nat → Prop} (L : Laws P) : AtRow P 59590 124416 :=
  makeRow L 59590 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨229348,0⟩ ⟨621023,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07071 {P : Nat → Prop} (L : Laws P) : AtRow P 121798 124416 :=
  makeRow L 121798 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨395521,0⟩ ⟨830975,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07072 {P : Nat → Prop} (L : Laws P) : AtRow P 85510 124416 :=
  makeRow L 85510 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨308188,0⟩ ⟨597800,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07073 {P : Nat → Prop} (L : Laws P) : AtRow P 23302 124416 :=
  makeRow L 23302 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨83986,0⟩ ⟨420653,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07074 {P : Nat → Prop} (L : Laws P) : AtRow P 64774 124416 :=
  makeRow L 64774 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨221599,0⟩ ⟨538751,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07075 {P : Nat → Prop} (L : Laws P) : AtRow P 16390 124416 :=
  makeRow L 16390 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨47314,0⟩ ⟨400970,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07076 {P : Nat → Prop} (L : Laws P) : AtRow P 57862 124416 :=
  makeRow L 57862 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨185371,0⟩ ⟨519068,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07077 {P : Nat → Prop} (L : Laws P) : AtRow P 99334 124416 :=
  makeRow L 99334 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨268508,0⟩ ⟨637166,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07078 {P : Nat → Prop} (L : Laws P) : AtRow P 37126 124416 :=
  makeRow L 37126 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨128747,0⟩ ⟨460019,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07079 {P : Nat → Prop} (L : Laws P) : AtRow P 78598 124416 :=
  makeRow L 78598 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨159343,0⟩ ⟨578117,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07080 {P : Nat → Prop} (L : Laws P) : AtRow P 120070 124416 :=
  makeRow L 120070 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨365128,0⟩ ⟨696215,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07081 {P : Nat → Prop} (L : Laws P) : AtRow P 9478 124416 :=
  makeRow L 9478 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨27362,0⟩ ⟨381287,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07082 {P : Nat → Prop} (L : Laws P) : AtRow P 50950 124416 :=
  makeRow L 50950 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨174307,0⟩ ⟨499385,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07083 {P : Nat → Prop} (L : Laws P) : AtRow P 1702 124416 :=
  makeRow L 1702 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨5908,0⟩ ⟨359144,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07084 {P : Nat → Prop} (L : Laws P) : AtRow P 43174 124416 :=
  makeRow L 43174 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨155606,0⟩ ⟨477242,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07085 {P : Nat → Prop} (L : Laws P) : AtRow P 15526 124416 :=
  makeRow L 15526 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨31478,0⟩ ⟨398510,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07086 {P : Nat → Prop} (L : Laws P) : AtRow P 77734 124416 :=
  makeRow L 77734 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨186775,0⟩ ⟨539069,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07087 {P : Nat → Prop} (L : Laws P) : AtRow P 119206 124416 :=
  makeRow L 119206 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨322223,0⟩ ⟨433107,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07088 {P : Nat → Prop} (L : Laws P) : AtRow P 10513 124416 :=
  makeRow L 10513 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨26978,0⟩ ⟨159917,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07089 {P : Nat → Prop} (L : Laws P) : AtRow P 31249 124416 :=
  makeRow L 31249 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨112628,0⟩ ⟨443283,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07090 {P : Nat → Prop} (L : Laws P) : AtRow P 72721 124416 :=
  makeRow L 72721 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨236153,0⟩ ⟨233645,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07091 {P : Nat → Prop} (L : Laws P) : AtRow P 114193 124416 :=
  makeRow L 114193 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨365834,0⟩ ⟨536873,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07092 {P : Nat → Prop} (L : Laws P) : AtRow P 3601 124416 :=
  makeRow L 3601 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨11540,0⟩ ⟨455175,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07093 {P : Nat → Prop} (L : Laws P) : AtRow P 45073 124416 :=
  makeRow L 45073 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H]
    ⟨121838,0⟩ ⟨572029,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07094 {P : Nat → Prop} (L : Laws P) : AtRow P 65809 124416 :=
  makeRow L 65809 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨158123,0⟩ ⟨676359,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07095 {P : Nat → Prop} (L : Laws P) : AtRow P 58897 124416 :=
  makeRow L 58897 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨188687,0⟩ ⟨696019,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07096 {P : Nat → Prop} (L : Laws P) : AtRow P 100369 124416 :=
  makeRow L 100369 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨361741,0⟩ ⟨799239,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07097 {P : Nat → Prop} (L : Laws P) : AtRow P 38161 124416 :=
  makeRow L 38161 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨122257,0⟩ ⟨578055,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07098 {P : Nat → Prop} (L : Laws P) : AtRow P 121105 124416 :=
  makeRow L 121105 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨436475,0⟩ ⟨932215,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07099 {P : Nat → Prop} (L : Laws P) : AtRow P 43345 124416 :=
  makeRow L 43345 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨117167,0⟩ ⟨566197,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07100 {P : Nat → Prop} (L : Laws P) : AtRow P 84817 124416 :=
  makeRow L 84817 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨229268,0⟩ ⟨743943,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07101 {P : Nat → Prop} (L : Laws P) : AtRow P 22609 124416 :=
  makeRow L 22609 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨73424,0⟩ ⟨522759,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07102 {P : Nat → Prop} (L : Laws P) : AtRow P 105553 124416 :=
  makeRow L 105553 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨253616,0⟩ ⟨776149,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07103 {P : Nat → Prop} (L : Laws P) : AtRow P 32977 124416 :=
  makeRow L 32977 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨79237,0⟩ ⟨531205,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07104 {P : Nat → Prop} (L : Laws P) : AtRow P 74449 124416 :=
  makeRow L 74449 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨203989,0⟩ ⟨671173,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07105 {P : Nat → Prop} (L : Laws P) : AtRow P 115921 124416 :=
  makeRow L 115921 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨286180,0⟩ ⟨854535,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07106 {P : Nat → Prop} (L : Laws P) : AtRow P 5329 124416 :=
  makeRow L 5329 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨15386,0⟩ ⟨437893,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07107 {P : Nat → Prop} (L : Laws P) : AtRow P 46801 124416 :=
  makeRow L 46801 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨149936,0⟩ ⟨577861,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07108 {P : Nat → Prop} (L : Laws P) : AtRow P 88273 124416 :=
  makeRow L 88273 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨318146,0⟩ ⟨252077,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07109 {P : Nat → Prop} (L : Laws P) : AtRow P 15697 124416 :=
  makeRow L 15697 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨42433,0⟩ ⟨472885,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07110 {P : Nat → Prop} (L : Laws P) : AtRow P 57169 124416 :=
  makeRow L 57169 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨183151,0⟩ ⟨215213,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07111 {P : Nat → Prop} (L : Laws P) : AtRow P 98641 124416 :=
  makeRow L 98641 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨355513,0⟩ ⟨752821,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07112 {P : Nat → Prop} (L : Laws P) : AtRow P 36433 124416 :=
  makeRow L 36433 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨110794,0⟩ ⟨542869,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07113 {P : Nat → Prop} (L : Laws P) : AtRow P 77905 124416 :=
  makeRow L 77905 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨266521,0⟩ ⟨682837,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07114 {P : Nat → Prop} (L : Laws P) : AtRow P 119377 124416 :=
  makeRow L 119377 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨322685,0⟩ ⟨288941,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07115 {P : Nat → Prop} (L : Laws P) : AtRow P 8785 124416 :=
  makeRow L 8785 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨30058,0⟩ ⟨449557,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07116 {P : Nat → Prop} (L : Laws P) : AtRow P 50257 124416 :=
  makeRow L 50257 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨167689,0⟩ ⟨621063,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07117 {P : Nat → Prop} (L : Laws P) : AtRow P 91729 124416 :=
  makeRow L 91729 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨278945,0⟩ ⟨729493,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07118 {P : Nat → Prop} (L : Laws P) : AtRow P 29521 124416 :=
  makeRow L 29521 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨106400,0⟩ ⟨519541,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07119 {P : Nat → Prop} (L : Laws P) : AtRow P 70993 124416 :=
  makeRow L 70993 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨242875,0⟩ ⟨659509,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07120 {P : Nat → Prop} (L : Laws P) : AtRow P 112465 124416 :=
  makeRow L 112465 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨360298,0⟩ ⟨842247,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07121 {P : Nat → Prop} (L : Laws P) : AtRow P 1297 124416 :=
  makeRow L 1297 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨4159,0⟩ ⟨477319,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07122 {P : Nat → Prop} (L : Laws P) : AtRow P 42769 124416 :=
  makeRow L 42769 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨91346,0⟩ ⟨634783,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07123 {P : Nat → Prop} (L : Laws P) : AtRow P 84241 124416 :=
  makeRow L 84241 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨194753,0⟩ ⟨792247,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07124 {P : Nat → Prop} (L : Laws P) : AtRow P 28945 124416 :=
  makeRow L 28945 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨66920,0⟩ ⟨582295,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07125 {P : Nat → Prop} (L : Laws P) : AtRow P 70417 124416 :=
  makeRow L 70417 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨150395,0⟩ ⟨739759,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07126 {P : Nat → Prop} (L : Laws P) : AtRow P 111889 124416 :=
  makeRow L 111889 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨358453,0⟩ ⟨897223,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07127 {P : Nat → Prop} (L : Laws P) : AtRow P 6481 124416 :=
  makeRow L 6481 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨22480,0⟩ ⟨441781,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07128 {P : Nat → Prop} (L : Laws P) : AtRow P 47953 124416 :=
  makeRow L 47953 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨115220,0⟩ ⟨581749,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07129 {P : Nat → Prop} (L : Laws P) : AtRow P 89425 124416 :=
  makeRow L 89425 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨344173,0⟩ ⟨721717,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07130 {P : Nat → Prop} (L : Laws P) : AtRow P 27217 124416 :=
  makeRow L 27217 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨98096,0⟩ ⟨511765,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07131 {P : Nat → Prop} (L : Laws P) : AtRow P 68689 124416 :=
  makeRow L 68689 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨247564,0⟩ ⟨651733,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07132 {P : Nat → Prop} (L : Laws P) : AtRow P 110161 124416 :=
  makeRow L 110161 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨254675,0⟩ ⟨791701,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07133 {P : Nat → Prop} (L : Laws P) : AtRow P 79057 124416 :=
  makeRow L 79057 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨180308,0⟩ ⟨686725,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07134 {P : Nat → Prop} (L : Laws P) : AtRow P 120529 124416 :=
  makeRow L 120529 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨386132,0⟩ ⟨826693,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07135 {P : Nat → Prop} (L : Laws P) : AtRow P 721 124416 :=
  makeRow L 721 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨2603,0⟩ ⟨422341,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07136 {P : Nat → Prop} (L : Laws P) : AtRow P 83665 124416 :=
  makeRow L 83665 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨268034,0⟩ ⟨702277,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07137 {P : Nat → Prop} (L : Laws P) : AtRow P 11089 124416 :=
  makeRow L 11089 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨39970,0⟩ ⟨457333,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07138 {P : Nat → Prop} (L : Laws P) : AtRow P 94033 124416 :=
  makeRow L 94033 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨301249,0⟩ ⟨737269,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07139 {P : Nat → Prop} (L : Laws P) : AtRow P 31825 124416 :=
  makeRow L 31825 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨76469,0⟩ ⟨527317,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07140 {P : Nat → Prop} (L : Laws P) : AtRow P 73297 124416 :=
  makeRow L 73297 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨222895,0⟩ ⟨667285,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07141 {P : Nat → Prop} (L : Laws P) : AtRow P 24913 124416 :=
  makeRow L 24913 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨75763,0⟩ ⟨503989,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07142 {P : Nat → Prop} (L : Laws P) : AtRow P 66385 124416 :=
  makeRow L 66385 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨134584,0⟩ ⟨643957,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07143 {P : Nat → Prop} (L : Laws P) : AtRow P 107857 124416 :=
  makeRow L 107857 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨266272,0⟩ ⟨783925,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07144 {P : Nat → Prop} (L : Laws P) : AtRow P 56017 124416 :=
  makeRow L 56017 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨170348,0⟩ ⟨608965,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07145 {P : Nat → Prop} (L : Laws P) : AtRow P 97489 124416 :=
  makeRow L 97489 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨351361,0⟩ ⟨748933,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07146 {P : Nat → Prop} (L : Laws P) : AtRow P 69841 124416 :=
  makeRow L 69841 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨251716,0⟩ ⟨655621,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07147 {P : Nat → Prop} (L : Laws P) : AtRow P 111313 124416 :=
  makeRow L 111313 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨271105,0⟩ ⟨795589,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07148 {P : Nat → Prop} (L : Laws P) : AtRow P 18001 124416 :=
  makeRow L 18001 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨46190,0⟩ ⟨480661,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07149 {P : Nat → Prop} (L : Laws P) : AtRow P 100945 124416 :=
  makeRow L 100945 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨204647,0⟩ ⟨760597,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07150 {P : Nat → Prop} (L : Laws P) : AtRow P 38737 124416 :=
  makeRow L 38737 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨124102,0⟩ ⟨550645,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07151 {P : Nat → Prop} (L : Laws P) : AtRow P 80209 124416 :=
  makeRow L 80209 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨254035,0⟩ ⟨690613,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07152 {P : Nat → Prop} (L : Laws P) : AtRow P 33553 124416 :=
  makeRow L 33553 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨71663,0⟩ ⟨533149,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07153 {P : Nat → Prop} (L : Laws P) : AtRow P 116497 124416 :=
  makeRow L 116497 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨248810,0⟩ ⟨813085,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07154 {P : Nat → Prop} (L : Laws P) : AtRow P 5905 124416 :=
  makeRow L 5905 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨12614,0⟩ ⟨439837,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07155 {P : Nat → Prop} (L : Laws P) : AtRow P 47377 124416 :=
  makeRow L 47377 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨128066,0⟩ ⟨579805,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07156 {P : Nat → Prop} (L : Laws P) : AtRow P 88849 124416 :=
  makeRow L 88849 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨189761,0⟩ ⟨719773,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07157 {P : Nat → Prop} (L : Laws P) : AtRow P 26641 124416 :=
  makeRow L 26641 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨98660,0⟩ ⟨509821,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07158 {P : Nat → Prop} (L : Laws P) : AtRow P 68113 124416 :=
  makeRow L 68113 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨207131,0⟩ ⟨649789,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07159 {P : Nat → Prop} (L : Laws P) : AtRow P 109585 124416 :=
  makeRow L 109585 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨400345,0⟩ ⟨789757,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07160 {P : Nat → Prop} (L : Laws P) : AtRow P 19729 124416 :=
  makeRow L 19729 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨63208,0⟩ ⟨486493,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07161 {P : Nat → Prop} (L : Laws P) : AtRow P 102673 124416 :=
  makeRow L 102673 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨370045,0⟩ ⟨766429,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07162 {P : Nat → Prop} (L : Laws P) : AtRow P 81937 124416 :=
  makeRow L 81937 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨280315,0⟩ ⟨696445,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07163 {P : Nat → Prop} (L : Laws P) : AtRow P 63145 124416 :=
  makeRow L 63145 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨230689,0⟩ ⟨633022,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07164 {P : Nat → Prop} (L : Laws P) : AtRow P 104617 124416 :=
  makeRow L 104617 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨335156,0⟩ ⟨772990,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07165 {P : Nat → Prop} (L : Laws P) : AtRow P 4393 124416 :=
  makeRow L 4393 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨14077,0⟩ ⟨434734,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07166 {P : Nat → Prop} (L : Laws P) : AtRow P 45865 124416 :=
  makeRow L 45865 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨110203,0⟩ ⟨574702,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07167 {P : Nat → Prop} (L : Laws P) : AtRow P 87337 124416 :=
  makeRow L 87337 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨319069,0⟩ ⟨714670,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07168 {P : Nat → Prop} (L : Laws P) : AtRow P 25129 124416 :=
  makeRow L 25129 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨67928,0⟩ ⟨504718,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07169 {P : Nat → Prop} (L : Laws P) : AtRow P 66601 124416 :=
  makeRow L 66601 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨256331,0⟩ ⟨644686,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07170 {P : Nat → Prop} (L : Laws P) : AtRow P 108073 124416 :=
  makeRow L 108073 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨369727,0⟩ ⟨784654,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07171 {P : Nat → Prop} (L : Laws P) : AtRow P 35497 124416 :=
  makeRow L 35497 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨91081,0⟩ ⟨539710,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07172 {P : Nat → Prop} (L : Laws P) : AtRow P 76969 124416 :=
  makeRow L 76969 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨184937,0⟩ ⟨679678,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07173 {P : Nat → Prop} (L : Laws P) : AtRow P 118441 124416 :=
  makeRow L 118441 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨320155,0⟩ ⟨819646,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07174 {P : Nat → Prop} (L : Laws P) : AtRow P 7849 124416 :=
  makeRow L 7849 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨30214,0⟩ ⟨446398,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07175 {P : Nat → Prop} (L : Laws P) : AtRow P 49321 124416 :=
  makeRow L 49321 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨158009,0⟩ ⟨586366,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07176 {P : Nat → Prop} (L : Laws P) : AtRow P 90793 124416 :=
  makeRow L 90793 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨218152,0⟩ ⟨726334,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07177 {P : Nat → Prop} (L : Laws P) : AtRow P 18217 124416 :=
  makeRow L 18217 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨46744,0⟩ ⟨481390,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07178 {P : Nat → Prop} (L : Laws P) : AtRow P 101161 124416 :=
  makeRow L 101161 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨364595,0⟩ ⟨761326,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07179 {P : Nat → Prop} (L : Laws P) : AtRow P 38953 124416 :=
  makeRow L 38953 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨133264,0⟩ ⟨551374,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07180 {P : Nat → Prop} (L : Laws P) : AtRow P 80425 124416 :=
  makeRow L 80425 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨289861,0⟩ ⟨691342,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07181 {P : Nat → Prop} (L : Laws P) : AtRow P 54505 124416 :=
  makeRow L 54505 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨116411,0⟩ ⟨603862,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07182 {P : Nat → Prop} (L : Laws P) : AtRow P 95977 124416 :=
  makeRow L 95977 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨307477,0⟩ ⟨743830,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07183 {P : Nat → Prop} (L : Laws P) : AtRow P 33769 124416 :=
  makeRow L 33769 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨81140,0⟩ ⟨533878,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07184 {P : Nat → Prop} (L : Laws P) : AtRow P 116713 124416 :=
  makeRow L 116713 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨373907,0⟩ ⟨813814,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07185 {P : Nat → Prop} (L : Laws P) : AtRow P 47593 124416 :=
  makeRow L 47593 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨114355,0⟩ ⟨580534,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07186 {P : Nat → Prop} (L : Laws P) : AtRow P 89065 124416 :=
  makeRow L 89065 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨180563,0⟩ ⟨720502,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07187 {P : Nat → Prop} (L : Laws P) : AtRow P 26857 124416 :=
  makeRow L 26857 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨57362,0⟩ ⟨510550,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07188 {P : Nat → Prop} (L : Laws P) : AtRow P 109801 124416 :=
  makeRow L 109801 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨234509,0⟩ ⟨790486,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07189 {P : Nat → Prop} (L : Laws P) : AtRow P 19945 124416 :=
  makeRow L 19945 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨68237,0⟩ ⟨487222,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07190 {P : Nat → Prop} (L : Laws P) : AtRow P 102889 124416 :=
  makeRow L 102889 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨370823,0⟩ ⟨767158,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07191 {P : Nat → Prop} (L : Laws P) : AtRow P 40681 124416 :=
  makeRow L 40681 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨130330,0⟩ ⟨557206,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07192 {P : Nat → Prop} (L : Laws P) : AtRow P 82153 124416 :=
  makeRow L 82153 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨175460,0⟩ ⟨697174,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07193 {P : Nat → Prop} (L : Laws P) : AtRow P 123625 124416 :=
  makeRow L 123625 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨297038,0⟩ ⟨837142,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07194 {P : Nat → Prop} (L : Laws P) : AtRow P 3817 124416 :=
  makeRow L 3817 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨12232,0⟩ ⟨486887,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07195 {P : Nat → Prop} (L : Laws P) : AtRow P 86761 124416 :=
  makeRow L 86761 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨312697,0⟩ ⟨750855,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07196 {P : Nat → Prop} (L : Laws P) : AtRow P 24553 124416 :=
  makeRow L 24553 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨78662,0⟩ ⟨529671,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07197 {P : Nat → Prop} (L : Laws P) : AtRow P 100585 124416 :=
  makeRow L 100585 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨214826,0⟩ ⟨759382,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07198 {P : Nat → Prop} (L : Laws P) : AtRow P 38377 124416 :=
  makeRow L 38377 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨147706,0⟩ ⟨549430,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07199 {P : Nat → Prop} (L : Laws P) : AtRow P 22825 124416 :=
  makeRow L 22825 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨73126,0⟩ ⟨294484,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07200 {P : Nat → Prop} (L : Laws P) : AtRow P 64297 124416 :=
  makeRow L 64297 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨132130,0⟩ ⟨377428,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07201 {P : Nat → Prop} (L : Laws P) : AtRow P 105769 124416 :=
  makeRow L 105769 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨254135,0⟩ ⟨272813,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07202 {P : Nat → Prop} (L : Laws P) : AtRow P 12457 124416 :=
  makeRow L 12457 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨39911,0⟩ ⟨162221,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07203 {P : Nat → Prop} (L : Laws P) : AtRow P 53929 124416 :=
  makeRow L 53929 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨194368,0⟩ ⟨356692,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07204 {P : Nat → Prop} (L : Laws P) : AtRow P 95401 124416 :=
  makeRow L 95401 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨314029,0⟩ ⟨439636,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07205 {P : Nat → Prop} (L : Laws P) : AtRow P 9001 124416 :=
  makeRow L 9001 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨18500,0⟩ ⟨266836,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07206 {P : Nat → Prop} (L : Laws P) : AtRow P 50473 124416 :=
  makeRow L 50473 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨172675,0⟩ ⟨349780,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07207 {P : Nat → Prop} (L : Laws P) : AtRow P 29737 124416 :=
  makeRow L 29737 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨70639,0⟩ ⟨308308,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07208 {P : Nat → Prop} (L : Laws P) : AtRow P 71209 124416 :=
  makeRow L 71209 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨256646,0⟩ ⟨391252,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07209 {P : Nat → Prop} (L : Laws P) : AtRow P 112681 124416 :=
  makeRow L 112681 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨308741,0⟩ ⟨474196,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07210 {P : Nat → Prop} (L : Laws P) : AtRow P 40105 124416 :=
  makeRow L 40105 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨81307,0⟩ ⟨329044,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07211 {P : Nat → Prop} (L : Laws P) : AtRow P 81577 124416 :=
  makeRow L 81577 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨294013,0⟩ ⟨411988,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07212 {P : Nat → Prop} (L : Laws P) : AtRow P 123049 124416 :=
  makeRow L 123049 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨394205,0⟩ ⟨494932,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07213 {P : Nat → Prop} (L : Laws P) : AtRow P 15337 124416 :=
  makeRow L 15337 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨55280,0⟩ ⟨530629,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07214 {P : Nat → Prop} (L : Laws P) : AtRow P 56809 124416 :=
  makeRow L 56809 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨172756,0⟩ ⟨688093,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07215 {P : Nat → Prop} (L : Laws P) : AtRow P 36073 124416 :=
  makeRow L 36073 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨77045,0⟩ ⟨609361,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07216 {P : Nat → Prop} (L : Laws P) : AtRow P 77545 124416 :=
  makeRow L 77545 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨248428,0⟩ ⟨766825,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07217 {P : Nat → Prop} (L : Laws P) : AtRow P 119017 124416 :=
  makeRow L 119017 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨254192,0⟩ ⟨924289,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07218 {P : Nat → Prop} (L : Laws P) : AtRow P 49897 124416 :=
  makeRow L 49897 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨119891,0⟩ ⟨588310,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07219 {P : Nat → Prop} (L : Laws P) : AtRow P 112105 124416 :=
  makeRow L 112105 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨404038,0⟩ ⟨798262,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07220 {P : Nat → Prop} (L : Laws P) : AtRow P 3241 124416 :=
  makeRow L 3241 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨7790,0⟩ ⟨453895,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07221 {P : Nat → Prop} (L : Laws P) : AtRow P 44713 124416 :=
  makeRow L 44713 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.R,.H]
    ⟨135973,0⟩ ⟨400901,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07222 {P : Nat → Prop} (L : Laws P) : AtRow P 86185 124416 :=
  makeRow L 86185 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨276107,0⟩ ⟨710781,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07223 {P : Nat → Prop} (L : Laws P) : AtRow P 13609 124416 :=
  makeRow L 13609 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨49052,0⟩ ⟨393050,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07224 {P : Nat → Prop} (L : Laws P) : AtRow P 96553 124416 :=
  makeRow L 96553 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨309322,0⟩ ⟨629246,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07225 {P : Nat → Prop} (L : Laws P) : AtRow P 75817 124416 :=
  makeRow L 75817 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨291800,0⟩ ⟨570197,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07226 {P : Nat → Prop} (L : Laws P) : AtRow P 30889 124416 :=
  makeRow L 30889 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨98960,0⟩ ⟨393119,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07227 {P : Nat → Prop} (L : Laws P) : AtRow P 72361 124416 :=
  makeRow L 72361 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨260798,0⟩ ⟨498095,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07228 {P : Nat → Prop} (L : Laws P) : AtRow P 113833 124416 :=
  makeRow L 113833 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨410266,0⟩ ⟨603071,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07229 {P : Nat → Prop} (L : Laws P) : AtRow P 20521 124416 :=
  makeRow L 20521 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨46805,0⟩ ⟨412733,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07230 {P : Nat → Prop} (L : Laws P) : AtRow P 61993 124416 :=
  makeRow L 61993 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨214979,0⟩ ⟨707775,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07231 {P : Nat → Prop} (L : Laws P) : AtRow P 103465 124416 :=
  makeRow L 103465 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨279674,0⟩ ⟨865239,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07232 {P : Nat → Prop} (L : Laws P) : AtRow P 41257 124416 :=
  makeRow L 41257 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨132175,0⟩ ⟨629043,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07233 {P : Nat → Prop} (L : Laws P) : AtRow P 82729 124416 :=
  makeRow L 82729 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨298165,0⟩ ⟨786507,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07234 {P : Nat → Prop} (L : Laws P) : AtRow P 124201 124416 :=
  makeRow L 124201 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨283268,0⟩ ⟨943971,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07235 {P : Nat → Prop} (L : Laws P) : AtRow P 96985 124416 :=
  makeRow L 96985 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨294928,0⟩ ⟨840635,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07236 {P : Nat → Prop} (L : Laws P) : AtRow P 34777 124416 :=
  makeRow L 34777 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨133850,0⟩ ⟨604439,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07237 {P : Nat → Prop} (L : Laws P) : AtRow P 7129 124416 :=
  makeRow L 7129 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨15436,0⟩ ⟨374597,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07238 {P : Nat → Prop} (L : Laws P) : AtRow P 48601 124416 :=
  makeRow L 48601 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨175165,0⟩ ⟨492695,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07239 {P : Nat → Prop} (L : Laws P) : AtRow P 90073 124416 :=
  makeRow L 90073 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨312352,0⟩ ⟨610793,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07240 {P : Nat → Prop} (L : Laws P) : AtRow P 53785 124416 :=
  makeRow L 53785 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨109040,0⟩ ⟨507457,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07241 {P : Nat → Prop} (L : Laws P) : AtRow P 95257 124416 :=
  makeRow L 95257 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨305170,0⟩ ⟨625555,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07242 {P : Nat → Prop} (L : Laws P) : AtRow P 33049 124416 :=
  makeRow L 33049 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨84800,0⟩ ⟨559879,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07243 {P : Nat → Prop} (L : Laws P) : AtRow P 19225 124416 :=
  makeRow L 19225 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨43849,0⟩ ⟨484792,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07244 {P : Nat → Prop} (L : Laws P) : AtRow P 102169 124416 :=
  makeRow L 102169 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨349529,0⟩ ⟨764728,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07245 {P : Nat → Prop} (L : Laws P) : AtRow P 39961 124416 :=
  makeRow L 39961 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨128023,0⟩ ⟨554776,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07246 {P : Nat → Prop} (L : Laws P) : AtRow P 81433 124416 :=
  makeRow L 81433 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨293494,0⟩ ⟨694744,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07247 {P : Nat → Prop} (L : Laws P) : AtRow P 63289 124416 :=
  makeRow L 63289 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨202757,0⟩ ⟨712695,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07248 {P : Nat → Prop} (L : Laws P) : AtRow P 104761 124416 :=
  makeRow L 104761 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨251713,0⟩ ⟨870159,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07249 {P : Nat → Prop} (L : Laws P) : AtRow P 11449 124416 :=
  makeRow L 11449 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨41267,0⟩ ⟨386899,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07250 {P : Nat → Prop} (L : Laws P) : AtRow P 73657 124416 :=
  makeRow L 73657 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨235972,0⟩ ⟨564046,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07251 {P : Nat → Prop} (L : Laws P) : AtRow P 46009 124416 :=
  makeRow L 46009 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨110549,0⟩ ⟨575188,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07252 {P : Nat → Prop} (L : Laws P) : AtRow P 87481 124416 :=
  makeRow L 87481 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.R,.H]
    ⟨224461,0⟩ ⟨502277,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07253 {P : Nat → Prop} (L : Laws P) : AtRow P 25273 124416 :=
  makeRow L 25273 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.I,.R,.H]
    ⟨51238,0⟩ ⟨354821,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07254 {P : Nat → Prop} (L : Laws P) : AtRow P 108217 124416 :=
  makeRow L 108217 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨395347,0⟩ ⟨785140,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07255 {P : Nat → Prop} (L : Laws P) : AtRow P 77113 124416 :=
  makeRow L 77113 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨234499,0⟩ ⟨765183,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07256 {P : Nat → Prop} (L : Laws P) : AtRow P 118585 124416 :=
  makeRow L 118585 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨379904,0⟩ ⟨922647,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07257 {P : Nat → Prop} (L : Laws P) : AtRow P 43705 124416 :=
  makeRow L 43705 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨151562,0⟩ ⟨567412,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07258 {P : Nat → Prop} (L : Laws P) : AtRow P 105913 124416 :=
  makeRow L 105913 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨407630,0⟩ ⟨777364,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07259 {P : Nat → Prop} (L : Laws P) : AtRow P 12601 124416 :=
  makeRow L 12601 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨45419,0⟩ ⟨462436,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07260 {P : Nat → Prop} (L : Laws P) : AtRow P 16057 124416 :=
  makeRow L 16057 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨37630,0⟩ ⟨474100,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07261 {P : Nat → Prop} (L : Laws P) : AtRow P 99001 124416 :=
  makeRow L 99001 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨356810,0⟩ ⟨754036,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07262 {P : Nat → Prop} (L : Laws P) : AtRow P 36793 124416 :=
  makeRow L 36793 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨117874,0⟩ ⟨544084,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07263 {P : Nat → Prop} (L : Laws P) : AtRow P 78265 124416 :=
  makeRow L 78265 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨158668,0⟩ ⟨684052,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07264 {P : Nat → Prop} (L : Laws P) : AtRow P 119737 124416 :=
  makeRow L 119737 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨287696,0⟩ ⟨824020,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07265 {P : Nat → Prop} (L : Laws P) : AtRow P 50617 124416 :=
  makeRow L 50617 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨182431,0⟩ ⟨590740,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07266 {P : Nat → Prop} (L : Laws P) : AtRow P 92089 124416 :=
  makeRow L 92089 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨295021,0⟩ ⟨730708,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07267 {P : Nat → Prop} (L : Laws P) : AtRow P 29881 124416 :=
  makeRow L 29881 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨71798,0⟩ ⟨520756,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07268 {P : Nat → Prop} (L : Laws P) : AtRow P 112825 124416 :=
  makeRow L 112825 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨228731,0⟩ ⟨800692,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07269 {P : Nat → Prop} (L : Laws P) : AtRow P 123193 124416 :=
  makeRow L 123193 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨270340,0⟩ ⟨835684,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07270 {P : Nat → Prop} (L : Laws P) : AtRow P 32473 124416 :=
  makeRow L 32473 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨66733,0⟩ ⟨595691,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07271 {P : Nat → Prop} (L : Laws P) : AtRow P 73945 124416 :=
  makeRow L 73945 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨231043,0⟩ ⟨753155,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07272 {P : Nat → Prop} (L : Laws P) : AtRow P 115417 124416 :=
  makeRow L 115417 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨263234,0⟩ ⟨910619,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07273 {P : Nat → Prop} (L : Laws P) : AtRow P 101593 124416 :=
  makeRow L 101593 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨260669,0⟩ ⟨762784,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07274 {P : Nat → Prop} (L : Laws P) : AtRow P 44569 124416 :=
  makeRow L 44569 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨107089,0⟩ ⟨570328,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07275 {P : Nat → Prop} (L : Laws P) : AtRow P 86041 124416 :=
  makeRow L 86041 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨294355,0⟩ ⟨710296,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07276 {P : Nat → Prop} (L : Laws P) : AtRow P 23833 124416 :=
  makeRow L 23833 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨72478,0⟩ ⟨500344,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07277 {P : Nat → Prop} (L : Laws P) : AtRow P 106777 124416 :=
  makeRow L 106777 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨216470,0⟩ ⟨780280,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07278 {P : Nat → Prop} (L : Laws P) : AtRow P 58393 124416 :=
  makeRow L 58393 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨187072,0⟩ ⟨694106,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07279 {P : Nat → Prop} (L : Laws P) : AtRow P 99865 124416 :=
  makeRow L 99865 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨359924,0⟩ ⟨851570,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07280 {P : Nat → Prop} (L : Laws P) : AtRow P 37657 124416 :=
  makeRow L 37657 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨137575,0⟩ ⟨615374,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07281 {P : Nat → Prop} (L : Laws P) : AtRow P 120601 124416 :=
  makeRow L 120601 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨275057,0⟩ ⟨930302,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07282 {P : Nat → Prop} (L : Laws P) : AtRow P 51481 124416 :=
  makeRow L 51481 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨185545,0⟩ ⟨593656,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07283 {P : Nat → Prop} (L : Laws P) : AtRow P 113689 124416 :=
  makeRow L 113689 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨364219,0⟩ ⟨803608,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07284 {P : Nat → Prop} (L : Laws P) : AtRow P 42265 124416 :=
  makeRow L 42265 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨108446,0⟩ ⟨562552,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07285 {P : Nat → Prop} (L : Laws P) : AtRow P 83737 124416 :=
  makeRow L 83737 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨254642,0⟩ ⟨702520,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07286 {P : Nat → Prop} (L : Laws P) : AtRow P 21529 124416 :=
  makeRow L 21529 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨68974,0⟩ ⟨492568,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07287 {P : Nat → Prop} (L : Laws P) : AtRow P 104473 124416 :=
  makeRow L 104473 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨251021,0⟩ ⟨772504,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07288 {P : Nat → Prop} (L : Laws P) : AtRow P 7705 124416 :=
  makeRow L 7705 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨17816,0⟩ ⟨264244,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07289 {P : Nat → Prop} (L : Laws P) : AtRow P 49177 124416 :=
  makeRow L 49177 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨132931,0⟩ ⟨347188,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07290 {P : Nat → Prop} (L : Laws P) : AtRow P 90649 124416 :=
  makeRow L 90649 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨196247,0⟩ ⟨430132,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07291 {P : Nat → Prop} (L : Laws P) : AtRow P 28441 124416 :=
  makeRow L 28441 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨64868,0⟩ ⟨305716,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07292 {P : Nat → Prop} (L : Laws P) : AtRow P 69913 124416 :=
  makeRow L 69913 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨251975,0⟩ ⟨388660,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07293 {P : Nat → Prop} (L : Laws P) : AtRow P 111385 124416 :=
  makeRow L 111385 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨254038,0⟩ ⟨471604,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07294 {P : Nat → Prop} (L : Laws P) : AtRow P 13753 124416 :=
  makeRow L 13753 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨47054,0⟩ ⟨466324,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07295 {P : Nat → Prop} (L : Laws P) : AtRow P 55225 124416 :=
  makeRow L 55225 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨176923,0⟩ ⟨212909,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07296 {P : Nat → Prop} (L : Laws P) : AtRow P 96697 124416 :=
  makeRow L 96697 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨261380,0⟩ ⟨629656,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07297 {P : Nat → Prop} (L : Laws P) : AtRow P 34489 124416 :=
  makeRow L 34489 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨112001,0⟩ ⟨452509,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07298 {P : Nat → Prop} (L : Laws P) : AtRow P 75961 124416 :=
  makeRow L 75961 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨153997,0⟩ ⟨676276,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07299 {P : Nat → Prop} (L : Laws P) : AtRow P 117433 124416 :=
  makeRow L 117433 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨357109,0⟩ ⟨286637,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07300 {P : Nat → Prop} (L : Laws P) : AtRow P 48313 124416 :=
  makeRow L 48313 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨139460,0⟩ ⟨345460,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07301 {P : Nat → Prop} (L : Laws P) : AtRow P 89785 124416 :=
  makeRow L 89785 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨328010,0⟩ ⟨609973,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07302 {P : Nat → Prop} (L : Laws P) : AtRow P 27577 124416 :=
  makeRow L 27577 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨55909,0⟩ ⟨577102,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07303 {P : Nat → Prop} (L : Laws P) : AtRow P 110521 124416 :=
  makeRow L 110521 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨354070,0⟩ ⟨892030,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07304 {P : Nat → Prop} (L : Laws P) : AtRow P 20665 124416 :=
  makeRow L 20665 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨74482,0⟩ ⟨489652,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07305 {P : Nat → Prop} (L : Laws P) : AtRow P 62137 124416 :=
  makeRow L 62137 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨239150,0⟩ ⟨708322,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07306 {P : Nat → Prop} (L : Laws P) : AtRow P 82873 124416 :=
  makeRow L 82873 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨298684,0⟩ ⟨699604,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07307 {P : Nat → Prop} (L : Laws P) : AtRow P 124345 124416 :=
  makeRow L 124345 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨269195,0⟩ ⟨944518,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07308 {P : Nat → Prop} (L : Laws P) : AtRow P 82129 124416 :=
  makeRow L 82129 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨197335,0⟩ ⟨784229,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07309 {P : Nat → Prop} (L : Laws P) : AtRow P 337 124416 :=
  makeRow L 337 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨1219,0⟩ ⟨421045,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07310 {P : Nat → Prop} (L : Laws P) : AtRow P 41809 124416 :=
  makeRow L 41809 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨143035,0⟩ ⟨561013,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07311 {P : Nat → Prop} (L : Laws P) : AtRow P 83281 124416 :=
  makeRow L 83281 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨240395,0⟩ ⟨700981,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07312 {P : Nat → Prop} (L : Laws P) : AtRow P 21073 124416 :=
  makeRow L 21073 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨81109,0⟩ ⟨491029,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07313 {P : Nat → Prop} (L : Laws P) : AtRow P 62545 124416 :=
  makeRow L 62545 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨190199,0⟩ ⟨630997,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07314 {P : Nat → Prop} (L : Laws P) : AtRow P 104017 124416 :=
  makeRow L 104017 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨316312,0⟩ ⟨770965,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07315 {P : Nat → Prop} (L : Laws P) : AtRow P 7249 124416 :=
  makeRow L 7249 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨17420,0⟩ ⟨499919,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07316 {P : Nat → Prop} (L : Laws P) : AtRow P 48721 124416 :=
  makeRow L 48721 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨166681,0⟩ ⟨493037,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07317 {P : Nat → Prop} (L : Laws P) : AtRow P 69457 124416 :=
  makeRow L 69457 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨222517,0⟩ ⟨736115,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07318 {P : Nat → Prop} (L : Laws P) : AtRow P 110929 124416 :=
  makeRow L 110929 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨266533,0⟩ ⟨670184,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07319 {P : Nat → Prop} (L : Laws P) : AtRow P 57361 124416 :=
  makeRow L 57361 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨155053,0⟩ ⟨613501,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07320 {P : Nat → Prop} (L : Laws P) : AtRow P 98833 124416 :=
  makeRow L 98833 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨237470,0⟩ ⟨753469,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07321 {P : Nat → Prop} (L : Laws P) : AtRow P 36625 124416 :=
  makeRow L 36625 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨78224,0⟩ ⟨543517,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07322 {P : Nat → Prop} (L : Laws P) : AtRow P 78097 124416 :=
  makeRow L 78097 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨308834,0⟩ ⟨683485,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07323 {P : Nat → Prop} (L : Laws P) : AtRow P 119569 124416 :=
  makeRow L 119569 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨255371,0⟩ ⟨823453,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07324 {P : Nat → Prop} (L : Laws P) : AtRow P 46417 124416 :=
  makeRow L 46417 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨94103,0⟩ ⟨486476,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07325 {P : Nat → Prop} (L : Laws P) : AtRow P 108625 124416 :=
  makeRow L 108625 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨396838,0⟩ ⟨786517,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07326 {P : Nat → Prop} (L : Laws P) : AtRow P 91345 124416 :=
  makeRow L 91345 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H]
    ⟨185185,0⟩ ⟨819221,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07327 {P : Nat → Prop} (L : Laws P) : AtRow P 18769 124416 :=
  makeRow L 18769 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨67649,0⟩ ⟨407744,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07328 {P : Nat → Prop} (L : Laws P) : AtRow P 60241 124416 :=
  makeRow L 60241 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨217117,0⟩ ⟨525842,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07329 {P : Nat → Prop} (L : Laws P) : AtRow P 80977 124416 :=
  makeRow L 80977 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨194567,0⟩ ⟨584891,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07330 {P : Nat → Prop} (L : Laws P) : AtRow P 122449 124416 :=
  makeRow L 122449 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨279272,0⟩ ⟨702989,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07331 {P : Nat → Prop} (L : Laws P) : AtRow P 13585 124416 :=
  makeRow L 13585 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨43525,0⟩ ⟨465757,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07332 {P : Nat → Prop} (L : Laws P) : AtRow P 48145 124416 :=
  makeRow L 48145 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨164711,0⟩ ⟨582397,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07333 {P : Nat → Prop} (L : Laws P) : AtRow P 110353 124416 :=
  makeRow L 110353 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨235688,0⟩ ⟨792349,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07334 {P : Nat → Prop} (L : Laws P) : AtRow P 61969 124416 :=
  makeRow L 61969 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨223345,0⟩ ⟨629053,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07335 {P : Nat → Prop} (L : Laws P) : AtRow P 124177 124416 :=
  makeRow L 124177 124416
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨397819,0⟩ ⟨839005,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07336 {P : Nat → Prop} (L : Laws P) : AtRow P 1849 124416 :=
  makeRow L 1849 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨5927,0⟩ ⟨479415,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07337 {P : Nat → Prop} (L : Laws P) : AtRow P 95161 124416 :=
  makeRow L 95161 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨228647,0⟩ ⟨741076,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07338 {P : Nat → Prop} (L : Laws P) : AtRow P 32953 124416 :=
  makeRow L 32953 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨90293,0⟩ ⟨531124,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07339 {P : Nat → Prop} (L : Laws P) : AtRow P 29497 124416 :=
  makeRow L 29497 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨67277,0⟩ ⟨519460,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07340 {P : Nat → Prop} (L : Laws P) : AtRow P 19129 124416 :=
  makeRow L 19129 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨55220,0⟩ ⟨484468,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07341 {P : Nat → Prop} (L : Laws P) : AtRow P 60601 124416 :=
  makeRow L 60601 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨218414,0⟩ ⟨624436,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07342 {P : Nat → Prop} (L : Laws P) : AtRow P 81337 124416 :=
  makeRow L 81337 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨167146,0⟩ ⟨694420,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07343 {P : Nat → Prop} (L : Laws P) : AtRow P 122809 124416 :=
  makeRow L 122809 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨393436,0⟩ ⟨834388,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07344 {P : Nat → Prop} (L : Laws P) : AtRow P 83929 124416 :=
  makeRow L 83929 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨287129,0⟩ ⟨555589,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07345 {P : Nat → Prop} (L : Laws P) : AtRow P 21721 124416 :=
  makeRow L 21721 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨47026,0⟩ ⟨389701,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07346 {P : Nat → Prop} (L : Laws P) : AtRow P 73561 124416 :=
  makeRow L 73561 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨198842,0⟩ ⟨668176,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07347 {P : Nat → Prop} (L : Laws P) : AtRow P 115033 124416 :=
  makeRow L 115033 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨310943,0⟩ ⟨638533,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07348 {P : Nat → Prop} (L : Laws P) : AtRow P 4441 124416 :=
  makeRow L 4441 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨10673,0⟩ ⟨489257,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07349 {P : Nat → Prop} (L : Laws P) : AtRow P 87385 124416 :=
  makeRow L 87385 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨298952,0⟩ ⟨714832,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07350 {P : Nat → Prop} (L : Laws P) : AtRow P 56281 124416 :=
  makeRow L 56281 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨115657,0⟩ ⟨609856,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07351 {P : Nat → Prop} (L : Laws P) : AtRow P 97753 124416 :=
  makeRow L 97753 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨352312,0⟩ ⟨843551,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07352 {P : Nat → Prop} (L : Laws P) : AtRow P 35545 124416 :=
  makeRow L 35545 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨81070,0⟩ ⟨607355,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07353 {P : Nat → Prop} (L : Laws P) : AtRow P 118489 124416 :=
  makeRow L 118489 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨427046,0⟩ ⟨819808,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07354 {P : Nat → Prop} (L : Laws P) : AtRow P 6169 124416 :=
  makeRow L 6169 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨14825,0⟩ ⟨348229,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07355 {P : Nat → Prop} (L : Laws P) : AtRow P 47641 124416 :=
  makeRow L 47641 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨128779,0⟩ ⟨580696,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07356 {P : Nat → Prop} (L : Laws P) : AtRow P 89113 124416 :=
  makeRow L 89113 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨285487,0⟩ ⟨720664,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07357 {P : Nat → Prop} (L : Laws P) : AtRow P 26905 124416 :=
  makeRow L 26905 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨81820,0⟩ ⟨510712,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07358 {P : Nat → Prop} (L : Laws P) : AtRow P 68377 124416 :=
  makeRow L 68377 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨138622,0⟩ ⟨514117,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07359 {P : Nat → Prop} (L : Laws P) : AtRow P 109849 124416 :=
  makeRow L 109849 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨250535,0⟩ ⟨790648,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07360 {P : Nat → Prop} (L : Laws P) : AtRow P 19993 124416 :=
  makeRow L 19993 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨48040,0⟩ ⟨548306,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07361 {P : Nat → Prop} (L : Laws P) : AtRow P 102937 124416 :=
  makeRow L 102937 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨396176,0⟩ ⟨767320,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07362 {P : Nat → Prop} (L : Laws P) : AtRow P 40729 124416 :=
  makeRow L 40729 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨117568,0⟩ ⟨557368,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07363 {P : Nat → Prop} (L : Laws P) : AtRow P 82201 124416 :=
  makeRow L 82201 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨249971,0⟩ ⟨784502,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07364 {P : Nat → Prop} (L : Laws P) : AtRow P 10777 124416 :=
  makeRow L 10777 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨38845,0⟩ ⟨384985,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07365 {P : Nat → Prop} (L : Laws P) : AtRow P 93721 124416 :=
  makeRow L 93721 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨225187,0⟩ ⟨621181,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07366 {P : Nat → Prop} (L : Laws P) : AtRow P 72985 124416 :=
  makeRow L 72985 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨197285,0⟩ ⟨749510,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07367 {P : Nat → Prop} (L : Laws P) : AtRow P 24601 124416 :=
  makeRow L 24601 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨63124,0⟩ ⟨424351,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07368 {P : Nat → Prop} (L : Laws P) : AtRow P 12505 124416 :=
  makeRow L 12505 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨42784,0⟩ ⟨519875,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07369 {P : Nat → Prop} (L : Laws P) : AtRow P 53977 124416 :=
  makeRow L 53977 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨164144,0⟩ ⟨677339,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07370 {P : Nat → Prop} (L : Laws P) : AtRow P 74713 124416 :=
  makeRow L 74713 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨287551,0⟩ ⟨756071,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07371 {P : Nat → Prop} (L : Laws P) : AtRow P 116185 124416 :=
  makeRow L 116185 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨353314,0⟩ ⟨913535,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07372 {P : Nat → Prop} (L : Laws P) : AtRow P 47065 124416 :=
  makeRow L 47065 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨135857,0⟩ ⟨488321,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07373 {P : Nat → Prop} (L : Laws P) : AtRow P 109273 124416 :=
  makeRow L 109273 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨252622,0⟩ ⟨665468,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07374 {P : Nat → Prop} (L : Laws P) : AtRow P 78169 124416 :=
  makeRow L 78169 124416
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨187820,0⟩ ⟨455818,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07375 {P : Nat → Prop} (L : Laws P) : AtRow P 3001 124416 :=
  makeRow L 3001 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨10820,0⟩ ⟨483789,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07376 {P : Nat → Prop} (L : Laws P) : AtRow P 85945 124416 :=
  makeRow L 85945 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨275338,0⟩ ⟨266239,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07377 {P : Nat → Prop} (L : Laws P) : AtRow P 23737 124416 :=
  makeRow L 23737 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨91361,0⟩ ⟨187507,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07378 {P : Nat → Prop} (L : Laws P) : AtRow P 65209 124416 :=
  makeRow L 65209 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨158819,0⟩ ⟨719985,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07379 {P : Nat → Prop} (L : Laws P) : AtRow P 106681 124416 :=
  makeRow L 106681 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨288367,0⟩ ⟨877450,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07380 {P : Nat → Prop} (L : Laws P) : AtRow P 30649 124416 :=
  makeRow L 30649 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨98191,0⟩ ⟨523348,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07381 {P : Nat → Prop} (L : Laws P) : AtRow P 61753 124416 :=
  makeRow L 61753 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨222566,0⟩ ⟨628324,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07382 {P : Nat → Prop} (L : Laws P) : AtRow P 7609 124416 :=
  makeRow L 7609 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨27802,0⟩ ⟨501286,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07383 {P : Nat → Prop} (L : Laws P) : AtRow P 90553 124416 :=
  makeRow L 90553 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨326363,0⟩ ⟨612160,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07384 {P : Nat → Prop} (L : Laws P) : AtRow P 38713 124416 :=
  makeRow L 38713 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨124025,0⟩ ⟨619383,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07385 {P : Nat → Prop} (L : Laws P) : AtRow P 121657 124416 :=
  makeRow L 121657 124416
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨438464,0⟩ ⟨934311,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07386 {P : Nat → Prop} (L : Laws P) : AtRow P 11497 124416 :=
  makeRow L 11497 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨24557,0⟩ ⟨516049,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07387 {P : Nat → Prop} (L : Laws P) : AtRow P 52969 124416 :=
  makeRow L 52969 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨169696,0⟩ ⟨673513,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07388 {P : Nat → Prop} (L : Laws P) : AtRow P 73705 124416 :=
  makeRow L 73705 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨236126,0⟩ ⟨752245,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07389 {P : Nat → Prop} (L : Laws P) : AtRow P 115177 124416 :=
  makeRow L 115177 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨350249,0⟩ ⟨909709,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07390 {P : Nat → Prop} (L : Laws P) : AtRow P 6313 124416 :=
  makeRow L 6313 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨20228,0⟩ ⟨496365,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l07391 {P : Nat → Prop} (L : Laws P) : AtRow P 89257 124416 :=
  makeRow L 89257 124416
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨183422,0⟩ ⟨811293,472392⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
