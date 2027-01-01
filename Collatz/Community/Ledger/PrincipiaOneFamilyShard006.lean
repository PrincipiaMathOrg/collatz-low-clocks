import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l00576 {P : Nat → Prop} (L : Laws P) : AtRow P 15435 20736 :=
  makeRow L 15435 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨41725,0⟩ ⟨137341,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00577 {P : Nat → Prop} (L : Laws P) : AtRow P 8523 20736 :=
  makeRow L 8523 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨27308,0⟩ ⟨111097,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00578 {P : Nat → Prop} (L : Laws P) : AtRow P 18891 20736 :=
  makeRow L 18891 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨53798,0⟩ ⟨75231,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00579 {P : Nat → Prop} (L : Laws P) : AtRow P 123 20736 :=
  makeRow L 123 20736
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I]
    ⟨478,0⟩ ⟨39601,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00580 {P : Nat → Prop} (L : Laws P) : AtRow P 13947 20736 :=
  makeRow L 13947 20736
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I]
    ⟨40262,0⟩ ⟨65845,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00581 {P : Nat → Prop} (L : Laws P) : AtRow P 7035 20736 :=
  makeRow L 7035 20736
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I]
    ⟨19019,0⟩ ⟨52723,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00582 {P : Nat → Prop} (L : Laws P) : AtRow P 4731 20736 :=
  makeRow L 4731 20736
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I]
    ⟨16189,0⟩ ⟨48349,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00583 {P : Nat → Prop} (L : Laws P) : AtRow P 18555 20736 :=
  makeRow L 18555 20736
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I]
    ⟨50158,0⟩ ⟨74593,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00584 {P : Nat → Prop} (L : Laws P) : AtRow P 2427 20736 :=
  makeRow L 2427 20736
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I]
    ⟨5834,0⟩ ⟨43975,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00585 {P : Nat → Prop} (L : Laws P) : AtRow P 16251 20736 :=
  makeRow L 16251 20736
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I]
    ⟨39049,0⟩ ⟨70219,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00586 {P : Nat → Prop} (L : Laws P) : AtRow P 9339 20736 :=
  makeRow L 9339 20736
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I]
    ⟨18935,0⟩ ⟨57097,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00587 {P : Nat → Prop} (L : Laws P) : AtRow P 1995 20736 :=
  makeRow L 1995 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨5684,0⟩ ⟨43155,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00588 {P : Nat → Prop} (L : Laws P) : AtRow P 12363 20736 :=
  makeRow L 12363 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨39610,0⟩ ⟨125677,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00589 {P : Nat → Prop} (L : Laws P) : AtRow P 5451 20736 :=
  makeRow L 5451 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨13100,0⟩ ⟨99433,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00590 {P : Nat → Prop} (L : Laws P) : AtRow P 15819 20736 :=
  makeRow L 15819 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨45050,0⟩ ⟨69399,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00591 {P : Nat → Prop} (L : Laws P) : AtRow P 8907 20736 :=
  makeRow L 8907 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨25367,0⟩ ⟨56277,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00592 {P : Nat → Prop} (L : Laws P) : AtRow P 19275 20736 :=
  makeRow L 19275 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨46315,0⟩ ⟨151921,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00593 {P : Nat → Prop} (L : Laws P) : AtRow P 3147 20736 :=
  makeRow L 3147 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨8510,0⟩ ⟨90685,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00594 {P : Nat → Prop} (L : Laws P) : AtRow P 13515 20736 :=
  makeRow L 13515 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨38489,0⟩ ⟨65025,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00595 {P : Nat → Prop} (L : Laws P) : AtRow P 6603 20736 :=
  makeRow L 6603 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨18806,0⟩ ⟨51903,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00596 {P : Nat → Prop} (L : Laws P) : AtRow P 16971 20736 :=
  makeRow L 16971 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨36248,0⟩ ⟨143173,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00597 {P : Nat → Prop} (L : Laws P) : AtRow P 10059 20736 :=
  makeRow L 10059 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨20395,0⟩ ⟨116929,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00598 {P : Nat → Prop} (L : Laws P) : AtRow P 20427 20736 :=
  makeRow L 20427 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨58172,0⟩ ⟨78147,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00599 {P : Nat → Prop} (L : Laws P) : AtRow P 843 20736 :=
  makeRow L 843 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨2282,0⟩ ⟨81937,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00600 {P : Nat → Prop} (L : Laws P) : AtRow P 11211 20736 :=
  makeRow L 11211 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨31928,0⟩ ⟨60651,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00601 {P : Nat → Prop} (L : Laws P) : AtRow P 4299 20736 :=
  makeRow L 4299 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨12245,0⟩ ⟨47529,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00602 {P : Nat → Prop} (L : Laws P) : AtRow P 14667 20736 :=
  makeRow L 14667 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨46991,0⟩ ⟨134425,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00603 {P : Nat → Prop} (L : Laws P) : AtRow P 3759 20736 :=
  makeRow L 3759 20736
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨10049,0⟩ ⟨93007,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00604 {P : Nat → Prop} (L : Laws P) : AtRow P 17583 20736 :=
  makeRow L 17583 20736
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨63374,0⟩ ⟨145495,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00605 {P : Nat → Prop} (L : Laws P) : AtRow P 13119 20736 :=
  makeRow L 13119 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨50495,0⟩ ⟨101567,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00606 {P : Nat → Prop} (L : Laws P) : AtRow P 6207 20736 :=
  makeRow L 6207 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨19888,0⟩ ⟨80831,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00607 {P : Nat → Prop} (L : Laws P) : AtRow P 20031 20736 :=
  makeRow L 20031 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨68531,0⟩ ⟨122303,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00608 {P : Nat → Prop} (L : Laws P) : AtRow P 10815 20736 :=
  makeRow L 10815 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨32891,0⟩ ⟨94655,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00609 {P : Nat → Prop} (L : Laws P) : AtRow P 3903 20736 :=
  makeRow L 3903 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨11872,0⟩ ⟨73919,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00610 {P : Nat → Prop} (L : Laws P) : AtRow P 17727 20736 :=
  makeRow L 17727 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨63893,0⟩ ⟨115391,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00611 {P : Nat → Prop} (L : Laws P) : AtRow P 5055 20736 :=
  makeRow L 5055 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨10250,0⟩ ⟨87047,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00612 {P : Nat → Prop} (L : Laws P) : AtRow P 15423 20736 :=
  makeRow L 15423 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨46904,0⟩ ⟨108479,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00613 {P : Nat → Prop} (L : Laws P) : AtRow P 8511 20736 :=
  makeRow L 8511 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨18935,0⟩ ⟨87743,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00614 {P : Nat → Prop} (L : Laws P) : AtRow P 18879 20736 :=
  makeRow L 18879 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨57413,0⟩ ⟨133703,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00615 {P : Nat → Prop} (L : Laws P) : AtRow P 12351 20736 :=
  makeRow L 12351 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨39571,0⟩ ⟨99263,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00616 {P : Nat → Prop} (L : Laws P) : AtRow P 5439 20736 :=
  makeRow L 5439 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨16543,0⟩ ⟨78527,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00617 {P : Nat → Prop} (L : Laws P) : AtRow P 19263 20736 :=
  makeRow L 19263 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨46918,0⟩ ⟨119999,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00618 {P : Nat → Prop} (L : Laws P) : AtRow P 3135 20736 :=
  makeRow L 3135 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨7535,0⟩ ⟨71615,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00619 {P : Nat → Prop} (L : Laws P) : AtRow P 16959 20736 :=
  makeRow L 16959 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨40750,0⟩ ⟨113087,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00620 {P : Nat → Prop} (L : Laws P) : AtRow P 10047 20736 :=
  makeRow L 10047 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨33076,0⟩ ⟨92351,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00621 {P : Nat → Prop} (L : Laws P) : AtRow P 831 20736 :=
  makeRow L 831 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨2249,0⟩ ⟨64703,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00622 {P : Nat → Prop} (L : Laws P) : AtRow P 4287 20736 :=
  makeRow L 4287 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨10049,0⟩ ⟨79087,65536⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00623 {P : Nat → Prop} (L : Laws P) : AtRow P 14655 20736 :=
  makeRow L 14655 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨39616,0⟩ ⟨106175,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00624 {P : Nat → Prop} (L : Laws P) : AtRow P 7743 20736 :=
  makeRow L 7743 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨27910,0⟩ ⟨85439,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00625 {P : Nat → Prop} (L : Laws P) : AtRow P 63 20736 :=
  makeRow L 63 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨205,0⟩ ⟨62399,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00626 {P : Nat → Prop} (L : Laws P) : AtRow P 13887 20736 :=
  makeRow L 13887 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨47512,0⟩ ⟨103871,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00627 {P : Nat → Prop} (L : Laws P) : AtRow P 6975 20736 :=
  makeRow L 6975 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨25142,0⟩ ⟨83135,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00628 {P : Nat → Prop} (L : Laws P) : AtRow P 11583 20736 :=
  makeRow L 11583 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨27833,0⟩ ⟨96959,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00629 {P : Nat → Prop} (L : Laws P) : AtRow P 4671 20736 :=
  makeRow L 4671 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨12629,0⟩ ⟨76223,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00630 {P : Nat → Prop} (L : Laws P) : AtRow P 18495 20736 :=
  makeRow L 18495 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨59254,0⟩ ⟨117695,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00631 {P : Nat → Prop} (L : Laws P) : AtRow P 2367 20736 :=
  makeRow L 2367 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨6401,0⟩ ⟨69311,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00632 {P : Nat → Prop} (L : Laws P) : AtRow P 16191 20736 :=
  makeRow L 16191 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨35054,0⟩ ⟨110783,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00633 {P : Nat → Prop} (L : Laws P) : AtRow P 9279 20736 :=
  makeRow L 9279 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨33446,0⟩ ⟨90047,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00634 {P : Nat → Prop} (L : Laws P) : AtRow P 999 20736 :=
  makeRow L 999 20736
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨3422,0⟩ ⟨77283,73728⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00635 {P : Nat → Prop} (L : Laws P) : AtRow P 14823 20736 :=
  makeRow L 14823 20736
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨35618,0⟩ ⟨126435,73728⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00636 {P : Nat → Prop} (L : Laws P) : AtRow P 7911 20736 :=
  makeRow L 7911 20736
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨16898,0⟩ ⟨101859,73728⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00637 {P : Nat → Prop} (L : Laws P) : AtRow P 2623 20736 :=
  makeRow L 2623 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨7093,0⟩ ⟨70079,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00638 {P : Nat → Prop} (L : Laws P) : AtRow P 16447 20736 :=
  makeRow L 16447 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨52693,0⟩ ⟨111551,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00639 {P : Nat → Prop} (L : Laws P) : AtRow P 9535 20736 :=
  makeRow L 9535 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨28999,0⟩ ⟨90815,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00640 {P : Nat → Prop} (L : Laws P) : AtRow P 319 20736 :=
  makeRow L 319 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨730,0⟩ ⟨63167,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00641 {P : Nat → Prop} (L : Laws P) : AtRow P 14143 20736 :=
  makeRow L 14143 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨49048,0⟩ ⟨104639,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00642 {P : Nat → Prop} (L : Laws P) : AtRow P 12703 20736 :=
  makeRow L 12703 20736
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨33950,0⟩ ⟨63483,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00643 {P : Nat → Prop} (L : Laws P) : AtRow P 19615 20736 :=
  makeRow L 19615 20736
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨59651,0⟩ ⟨76605,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00644 {P : Nat → Prop} (L : Laws P) : AtRow P 11695 20736 :=
  makeRow L 11695 20736
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨42730,0⟩ ⟨123139,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00645 {P : Nat → Prop} (L : Laws P) : AtRow P 4783 20736 :=
  makeRow L 4783 20736
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨17242,0⟩ ⟨96895,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00646 {P : Nat → Prop} (L : Laws P) : AtRow P 18607 20736 :=
  makeRow L 18607 20736
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨73585,0⟩ ⟨149383,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00647 {P : Nat → Prop} (L : Laws P) : AtRow P 2479 20736 :=
  makeRow L 2479 20736
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨7945,0⟩ ⟨88147,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00648 {P : Nat → Prop} (L : Laws P) : AtRow P 9391 20736 :=
  makeRow L 9391 20736
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨28561,0⟩ ⟨114391,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00649 {P : Nat → Prop} (L : Laws P) : AtRow P 4711 20736 :=
  makeRow L 4711 20736
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨18136,0⟩ ⟨85887,69984⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00650 {P : Nat → Prop} (L : Laws P) : AtRow P 1855 20736 :=
  makeRow L 1855 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨5086,0⟩ ⟨67775,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00651 {P : Nat → Prop} (L : Laws P) : AtRow P 15679 20736 :=
  makeRow L 15679 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨56512,0⟩ ⟨109247,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00652 {P : Nat → Prop} (L : Laws P) : AtRow P 8767 20736 :=
  makeRow L 8767 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨21067,0⟩ ⟨88511,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00653 {P : Nat → Prop} (L : Laws P) : AtRow P 13375 20736 :=
  makeRow L 13375 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨40676,0⟩ ⟨102335,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00654 {P : Nat → Prop} (L : Laws P) : AtRow P 6463 20736 :=
  makeRow L 6463 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨19657,0⟩ ⟨81599,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00655 {P : Nat → Prop} (L : Laws P) : AtRow P 20287 20736 :=
  makeRow L 20287 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨49412,0⟩ ⟨123071,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00656 {P : Nat → Prop} (L : Laws P) : AtRow P 4159 20736 :=
  makeRow L 4159 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨13327,0⟩ ⟨74687,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00657 {P : Nat → Prop} (L : Laws P) : AtRow P 17983 20736 :=
  makeRow L 17983 20736
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨56192,0⟩ ⟨116159,62208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00658 {P : Nat → Prop} (L : Laws P) : AtRow P 18847 20736 :=
  makeRow L 18847 20736
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨45905,0⟩ ⟨75147,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00659 {P : Nat → Prop} (L : Laws P) : AtRow P 1099 20736 :=
  makeRow L 1099 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨3574,0⟩ ⟨82909,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00660 {P : Nat → Prop} (L : Laws P) : AtRow P 11467 20736 :=
  makeRow L 11467 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨32657,0⟩ ⟨61137,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00661 {P : Nat → Prop} (L : Laws P) : AtRow P 4555 20736 :=
  makeRow L 4555 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨12974,0⟩ ⟨48015,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00662 {P : Nat → Prop} (L : Laws P) : AtRow P 14923 20736 :=
  makeRow L 14923 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨31874,0⟩ ⟨135397,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00663 {P : Nat → Prop} (L : Laws P) : AtRow P 8011 20736 :=
  makeRow L 8011 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨16243,0⟩ ⟨109153,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00664 {P : Nat → Prop} (L : Laws P) : AtRow P 18379 20736 :=
  makeRow L 18379 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨52340,0⟩ ⟨74259,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00665 {P : Nat → Prop} (L : Laws P) : AtRow P 2251 20736 :=
  makeRow L 2251 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨6413,0⟩ ⟨43641,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00666 {P : Nat → Prop} (L : Laws P) : AtRow P 12619 20736 :=
  makeRow L 12619 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨40430,0⟩ ⟨126649,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00667 {P : Nat → Prop} (L : Laws P) : AtRow P 9163 20736 :=
  makeRow L 9163 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨26096,0⟩ ⟨56763,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00668 {P : Nat → Prop} (L : Laws P) : AtRow P 19531 20736 :=
  makeRow L 19531 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨56381,0⟩ ⟨152893,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00669 {P : Nat → Prop} (L : Laws P) : AtRow P 3403 20736 :=
  makeRow L 3403 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H]
    ⟨12269,0⟩ ⟨91657,78732⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00670 {P : Nat → Prop} (L : Laws P) : AtRow P 13771 20736 :=
  makeRow L 13771 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨39218,0⟩ ⟨65511,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00671 {P : Nat → Prop} (L : Laws P) : AtRow P 6859 20736 :=
  makeRow L 6859 20736
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨19535,0⟩ ⟨52389,39366⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
