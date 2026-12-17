import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l01632 {P : Nat → Prop} (L : Laws P) : AtRow P 107286 124416 :=
  makeRow L 107286 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨257780,0⟩ ⟨879747,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01633 {P : Nat → Prop} (L : Laws P) : AtRow P 13974 124416 :=
  makeRow L 13974 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨44771,0⟩ ⟨525453,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01634 {P : Nat → Prop} (L : Laws P) : AtRow P 96918 124416 :=
  makeRow L 96918 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨294725,0⟩ ⟨590227,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01635 {P : Nat → Prop} (L : Laws P) : AtRow P 12246 124416 :=
  makeRow L 12246 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨44140,0⟩ ⟨461237,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01636 {P : Nat → Prop} (L : Laws P) : AtRow P 53718 124416 :=
  makeRow L 53718 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨147188,0⟩ ⟨400803,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01637 {P : Nat → Prop} (L : Laws P) : AtRow P 95190 124416 :=
  makeRow L 95190 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨293420,0⟩ ⟨292809,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01638 {P : Nat → Prop} (L : Laws P) : AtRow P 32982 124416 :=
  makeRow L 32982 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨118874,0⟩ ⟨531221,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01639 {P : Nat → Prop} (L : Laws P) : AtRow P 74454 124416 :=
  makeRow L 74454 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨159017,0⟩ ⟨671189,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01640 {P : Nat → Prop} (L : Laws P) : AtRow P 115926 124416 :=
  makeRow L 115926 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨371386,0⟩ ⟨540771,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01641 {P : Nat → Prop} (L : Laws P) : AtRow P 5334 124416 :=
  makeRow L 5334 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨17092,0⟩ ⟨389253,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01642 {P : Nat → Prop} (L : Laws P) : AtRow P 88278 124416 :=
  makeRow L 88278 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨241880,0⟩ ⟨478563,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01643 {P : Nat → Prop} (L : Laws P) : AtRow P 26070 124416 :=
  makeRow L 26070 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨83522,0⟩ ⟨338595,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01644 {P : Nat → Prop} (L : Laws P) : AtRow P 67542 124416 :=
  makeRow L 67542 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨154046,0⟩ ⟨575877,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01645 {P : Nat → Prop} (L : Laws P) : AtRow P 109014 124416 :=
  makeRow L 109014 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨261932,0⟩ ⟨311241,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01646 {P : Nat → Prop} (L : Laws P) : AtRow P 19158 124416 :=
  makeRow L 19158 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨40919,0⟩ ⟨382867,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01647 {P : Nat → Prop} (L : Laws P) : AtRow P 81366 124416 :=
  makeRow L 81366 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨260669,0⟩ ⟨548755,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01648 {P : Nat → Prop} (L : Laws P) : AtRow P 122838 124416 :=
  makeRow L 122838 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨295147,0⟩ ⟨704097,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01649 {P : Nat → Prop} (L : Laws P) : AtRow P 73878 124416 :=
  makeRow L 73878 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨224662,0⟩ ⟨250967,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01650 {P : Nat → Prop} (L : Laws P) : AtRow P 15126 124416 :=
  makeRow L 15126 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨32749,0⟩ ⟨418629,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01651 {P : Nat → Prop} (L : Laws P) : AtRow P 56598 124416 :=
  makeRow L 56598 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨122531,0⟩ ⟨543045,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01652 {P : Nat → Prop} (L : Laws P) : AtRow P 98070 124416 :=
  makeRow L 98070 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨314182,0⟩ ⟨667461,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01653 {P : Nat → Prop} (L : Laws P) : AtRow P 35862 124416 :=
  makeRow L 35862 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨96940,0⟩ ⟨480837,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01654 {P : Nat → Prop} (L : Laws P) : AtRow P 77334 124416 :=
  makeRow L 77334 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨223229,0⟩ ⟨605253,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01655 {P : Nat → Prop} (L : Laws P) : AtRow P 118806 124416 :=
  makeRow L 118806 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨366215,0⟩ ⟨729669,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01656 {P : Nat → Prop} (L : Laws P) : AtRow P 18582 124416 :=
  makeRow L 18582 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H]
    ⟨44650,0⟩ ⟨482621,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01657 {P : Nat → Prop} (L : Laws P) : AtRow P 60054 124416 :=
  makeRow L 60054 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H]
    ⟨216443,0⟩ ⟨622589,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01658 {P : Nat → Prop} (L : Laws P) : AtRow P 101526 124416 :=
  makeRow L 101526 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H]
    ⟨274433,0⟩ ⟨762557,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01659 {P : Nat → Prop} (L : Laws P) : AtRow P 3030 124416 :=
  makeRow L 3030 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨9218,0⟩ ⟨215067,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01660 {P : Nat → Prop} (L : Laws P) : AtRow P 44502 124416 :=
  makeRow L 44502 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨142571,0⟩ ⟨285051,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01661 {P : Nat → Prop} (L : Laws P) : AtRow P 85974 124416 :=
  makeRow L 85974 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨196084,0⟩ ⟨355035,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01662 {P : Nat → Prop} (L : Laws P) : AtRow P 23766 124416 :=
  makeRow L 23766 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨76141,0⟩ ⟨500117,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01663 {P : Nat → Prop} (L : Laws P) : AtRow P 65238 124416 :=
  makeRow L 65238 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨139334,0⟩ ⟨640085,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01664 {P : Nat → Prop} (L : Laws P) : AtRow P 106710 124416 :=
  makeRow L 106710 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨288446,0⟩ ⟨780053,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01665 {P : Nat → Prop} (L : Laws P) : AtRow P 16854 124416 :=
  makeRow L 16854 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨51256,0⟩ ⟨238395,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01666 {P : Nat → Prop} (L : Laws P) : AtRow P 58326 124416 :=
  makeRow L 58326 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨224483,0⟩ ⟨308379,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01667 {P : Nat → Prop} (L : Laws P) : AtRow P 99798 124416 :=
  makeRow L 99798 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨319718,0⟩ ⟨378363,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01668 {P : Nat → Prop} (L : Laws P) : AtRow P 37590 124416 :=
  makeRow L 37590 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨80285,0⟩ ⟨546773,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01669 {P : Nat → Prop} (L : Laws P) : AtRow P 79062 124416 :=
  makeRow L 79062 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨253288,0⟩ ⟨686741,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01670 {P : Nat → Prop} (L : Laws P) : AtRow P 120534 124416 :=
  makeRow L 120534 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨257432,0⟩ ⟨826709,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01671 {P : Nat → Prop} (L : Laws P) : AtRow P 726 124416 :=
  makeRow L 726 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨1553,0⟩ ⟨444953,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01672 {P : Nat → Prop} (L : Laws P) : AtRow P 42198 124416 :=
  makeRow L 42198 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨135190,0⟩ ⟨592409,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01673 {P : Nat → Prop} (L : Laws P) : AtRow P 83670 124416 :=
  makeRow L 83670 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨178700,0⟩ ⟨468195,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01674 {P : Nat → Prop} (L : Laws P) : AtRow P 21462 124416 :=
  makeRow L 21462 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨73427,0⟩ ⟨328227,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01675 {P : Nat → Prop} (L : Laws P) : AtRow P 62934 124416 :=
  makeRow L 62934 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨201620,0⟩ ⟨666137,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01676 {P : Nat → Prop} (L : Laws P) : AtRow P 56022 124416 :=
  makeRow L 56022 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨119651,0⟩ ⟨427707,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01677 {P : Nat → Prop} (L : Laws P) : AtRow P 118230 124416 :=
  makeRow L 118230 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨378767,0⟩ ⟨575163,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01678 {P : Nat → Prop} (L : Laws P) : AtRow P 7638 124416 :=
  makeRow L 7638 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨24473,0⟩ ⟨445685,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01679 {P : Nat → Prop} (L : Laws P) : AtRow P 69846 124416 :=
  makeRow L 69846 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨212401,0⟩ ⟨655637,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01680 {P : Nat → Prop} (L : Laws P) : AtRow P 106134 124416 :=
  makeRow L 106134 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨340016,0⟩ ⟨546491,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01681 {P : Nat → Prop} (L : Laws P) : AtRow P 5910 124416 :=
  makeRow L 5910 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨18937,0⟩ ⟨293235,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01682 {P : Nat → Prop} (L : Laws P) : AtRow P 47382 124416 :=
  makeRow L 47382 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨113848,0⟩ ⟨610841,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01683 {P : Nat → Prop} (L : Laws P) : AtRow P 68118 124416 :=
  makeRow L 68118 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨233039,0⟩ ⟨433203,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01684 {P : Nat → Prop} (L : Laws P) : AtRow P 109590 124416 :=
  makeRow L 109590 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨374917,0⟩ ⟨832025,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01685 {P : Nat → Prop} (L : Laws P) : AtRow P 37014 124416 :=
  makeRow L 37014 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨100054,0⟩ ⟨363219,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01686 {P : Nat → Prop} (L : Laws P) : AtRow P 78486 124416 :=
  makeRow L 78486 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨188582,0⟩ ⟨721433,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01687 {P : Nat → Prop} (L : Laws P) : AtRow P 119958 124416 :=
  makeRow L 119958 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨311990,0⟩ ⟨868889,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01688 {P : Nat → Prop} (L : Laws P) : AtRow P 9366 124416 :=
  makeRow L 9366 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨33760,0⟩ ⟨317115,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01689 {P : Nat → Prop} (L : Laws P) : AtRow P 1086 124416 :=
  makeRow L 1086 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨2387,0⟩ ⟨167337,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01690 {P : Nat → Prop} (L : Laws P) : AtRow P 63294 124416 :=
  makeRow L 63294 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨152080,0⟩ ⟨250281,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01691 {P : Nat → Prop} (L : Laws P) : AtRow P 11454 124416 :=
  makeRow L 11454 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨36698,0⟩ ⟨515885,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01692 {P : Nat → Prop} (L : Laws P) : AtRow P 25278 124416 :=
  makeRow L 25278 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨91108,0⟩ ⟨284187,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01693 {P : Nat → Prop} (L : Laws P) : AtRow P 2238 124416 :=
  makeRow L 2238 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨6053,0⟩ ⟨320595,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01694 {P : Nat → Prop} (L : Laws P) : AtRow P 43710 124416 :=
  makeRow L 43710 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨132923,0⟩ ⟨425571,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01695 {P : Nat → Prop} (L : Laws P) : AtRow P 85182 124416 :=
  makeRow L 85182 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨272894,0⟩ ⟨530547,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01696 {P : Nat → Prop} (L : Laws P) : AtRow P 12606 124416 :=
  makeRow L 12606 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨49856,0⟩ ⟨346839,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01697 {P : Nat → Prop} (L : Laws P) : AtRow P 54078 124416 :=
  makeRow L 54078 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨194905,0⟩ ⟨451815,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01698 {P : Nat → Prop} (L : Laws P) : AtRow P 95550 124416 :=
  makeRow L 95550 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨306109,0⟩ ⟨556791,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01699 {P : Nat → Prop} (L : Laws P) : AtRow P 33342 124416 :=
  makeRow L 33342 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨80114,0⟩ ⟨399327,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01700 {P : Nat → Prop} (L : Laws P) : AtRow P 74814 124416 :=
  makeRow L 74814 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨162307,0⟩ ⟨504303,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01701 {P : Nat → Prop} (L : Laws P) : AtRow P 116286 124416 :=
  makeRow L 116286 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨314330,0⟩ ⟨609279,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01702 {P : Nat → Prop} (L : Laws P) : AtRow P 5694 124416 :=
  makeRow L 5694 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨21091,0⟩ ⟨247007,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01703 {P : Nat → Prop} (L : Laws P) : AtRow P 88638 124416 :=
  makeRow L 88638 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨269546,0⟩ ⟨757529,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01704 {P : Nat → Prop} (L : Laws P) : AtRow P 67902 124416 :=
  makeRow L 67902 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨261338,0⟩ ⟨365105,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01705 {P : Nat → Prop} (L : Laws P) : AtRow P 29886 124416 :=
  makeRow L 29886 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨95747,0⟩ ⟨548633,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01706 {P : Nat → Prop} (L : Laws P) : AtRow P 112830 124416 :=
  makeRow L 112830 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨386002,0⟩ ⟨533805,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01707 {P : Nat → Prop} (L : Laws P) : AtRow P 19518 124416 :=
  makeRow L 19518 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨42257,0⟩ ⟨323853,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01708 {P : Nat → Prop} (L : Laws P) : AtRow P 60990 124416 :=
  makeRow L 60990 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨198059,0⟩ ⟨659225,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01709 {P : Nat → Prop} (L : Laws P) : AtRow P 40254 124416 :=
  makeRow L 40254 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨128962,0⟩ ⟨390331,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01710 {P : Nat → Prop} (L : Laws P) : AtRow P 81726 124416 :=
  makeRow L 81726 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨248527,0⟩ ⟨463821,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01711 {P : Nat → Prop} (L : Laws P) : AtRow P 123198 124416 :=
  makeRow L 123198 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨296012,0⟩ ⟨880409,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01712 {P : Nat → Prop} (L : Laws P) : AtRow P 75966 124416 :=
  makeRow L 75966 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨273791,0⟩ ⟨380415,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01713 {P : Nat → Prop} (L : Laws P) : AtRow P 89790 124416 :=
  makeRow L 89790 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨204787,0⟩ ⟨761625,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01714 {P : Nat → Prop} (L : Laws P) : AtRow P 58686 124416 :=
  makeRow L 58686 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨188011,0⟩ ⟨651033,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01715 {P : Nat → Prop} (L : Laws P) : AtRow P 120894 124416 :=
  makeRow L 120894 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨367634,0⟩ ⟨872217,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01716 {P : Nat → Prop} (L : Laws P) : AtRow P 10302 124416 :=
  makeRow L 10302 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨40196,0⟩ ⟨255755,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01717 {P : Nat → Prop} (L : Laws P) : AtRow P 51774 124416 :=
  makeRow L 51774 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨139951,0⟩ ⟨469843,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01718 {P : Nat → Prop} (L : Laws P) : AtRow P 72510 124416 :=
  makeRow L 72510 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨279073,0⟩ ⟨373853,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01719 {P : Nat → Prop} (L : Laws P) : AtRow P 113982 124416 :=
  makeRow L 113982 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨365158,0⟩ ⟨635731,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01720 {P : Nat → Prop} (L : Laws P) : AtRow P 103614 124416 :=
  makeRow L 103614 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨331943,0⟩ ⟨304041,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01721 {P : Nat → Prop} (L : Laws P) : AtRow P 11262 124416 :=
  makeRow L 11262 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨36083,0⟩ ⟨386367,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01722 {P : Nat → Prop} (L : Laws P) : AtRow P 94206 124416 :=
  makeRow L 94206 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨254647,0⟩ ⟨622563,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01723 {P : Nat → Prop} (L : Laws P) : AtRow P 73470 124416 :=
  makeRow L 73470 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨178940,0⟩ ⟨751351,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01724 {P : Nat → Prop} (L : Laws P) : AtRow P 45822 124416 :=
  makeRow L 45822 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨146800,0⟩ ⟨538039,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01725 {P : Nat → Prop} (L : Laws P) : AtRow P 25086 124416 :=
  makeRow L 25086 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨85825,0⟩ ⟨425733,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01726 {P : Nat → Prop} (L : Laws P) : AtRow P 66558 124416 :=
  makeRow L 66558 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨213230,0⟩ ⟨543831,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01727 {P : Nat → Prop} (L : Laws P) : AtRow P 108030 124416 :=
  makeRow L 108030 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨221999,0⟩ ⟨661929,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01728 {P : Nat → Prop} (L : Laws P) : AtRow P 18174 124416 :=
  makeRow L 18174 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨43670,0⟩ ⟨253495,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01729 {P : Nat → Prop} (L : Laws P) : AtRow P 59646 124416 :=
  makeRow L 59646 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨127391,0⟩ ⟨327223,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01730 {P : Nat → Prop} (L : Laws P) : AtRow P 101118 124416 :=
  makeRow L 101118 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨323947,0⟩ ⟨400951,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01731 {P : Nat → Prop} (L : Laws P) : AtRow P 38910 124416 :=
  makeRow L 38910 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨140239,0⟩ ⟨465099,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01732 {P : Nat → Prop} (L : Laws P) : AtRow P 80382 124416 :=
  makeRow L 80382 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨217280,0⟩ ⟨583197,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01733 {P : Nat → Prop} (L : Laws P) : AtRow P 121854 124416 :=
  makeRow L 121854 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨390377,0⟩ ⟨701295,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01734 {P : Nat → Prop} (L : Laws P) : AtRow P 2622 124416 :=
  makeRow L 2622 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨5983,0⟩ ⟨482351,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01735 {P : Nat → Prop} (L : Laws P) : AtRow P 44094 124416 :=
  makeRow L 44094 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨125831,0⟩ ⟨639815,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01736 {P : Nat → Prop} (L : Laws P) : AtRow P 85566 124416 :=
  makeRow L 85566 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨260204,0⟩ ⟨797279,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01737 {P : Nat → Prop} (L : Laws P) : AtRow P 23358 124416 :=
  makeRow L 23358 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨72004,0⟩ ⟨561083,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01738 {P : Nat → Prop} (L : Laws P) : AtRow P 64830 124416 :=
  makeRow L 64830 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨207694,0⟩ ⟨718547,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01739 {P : Nat → Prop} (L : Laws P) : AtRow P 106302 124416 :=
  makeRow L 106302 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨388352,0⟩ ⟨876011,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01740 {P : Nat → Prop} (L : Laws P) : AtRow P 12990 124416 :=
  makeRow L 12990 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨35116,0⟩ ⟨521717,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01741 {P : Nat → Prop} (L : Laws P) : AtRow P 54462 124416 :=
  makeRow L 54462 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨174479,0⟩ ⟨679181,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01742 {P : Nat → Prop} (L : Laws P) : AtRow P 95934 124416 :=
  makeRow L 95934 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨345757,0⟩ ⟨836645,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01743 {P : Nat → Prop} (L : Laws P) : AtRow P 26814 124416 :=
  makeRow L 26814 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨96644,0⟩ ⟨574205,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01744 {P : Nat → Prop} (L : Laws P) : AtRow P 16446 124416 :=
  makeRow L 16446 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨50015,0⟩ ⟨534839,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01745 {P : Nat → Prop} (L : Laws P) : AtRow P 57918 124416 :=
  makeRow L 57918 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨139163,0⟩ ⟨692303,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01746 {P : Nat → Prop} (L : Laws P) : AtRow P 78654 124416 :=
  makeRow L 78654 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨212609,0⟩ ⟨771035,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01747 {P : Nat → Prop} (L : Laws P) : AtRow P 120126 124416 :=
  makeRow L 120126 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨384841,0⟩ ⟨928499,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01748 {P : Nat → Prop} (L : Laws P) : AtRow P 9534 124416 :=
  makeRow L 9534 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨30547,0⟩ ⟨508595,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01749 {P : Nat → Prop} (L : Laws P) : AtRow P 51006 124416 :=
  makeRow L 51006 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨155110,0⟩ ⟨666059,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01750 {P : Nat → Prop} (L : Laws P) : AtRow P 92478 124416 :=
  makeRow L 92478 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨249976,0⟩ ⟨685495,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01751 {P : Nat → Prop} (L : Laws P) : AtRow P 30270 124416 :=
  makeRow L 30270 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨65534,0⟩ ⟨488887,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01752 {P : Nat → Prop} (L : Laws P) : AtRow P 71742 124416 :=
  makeRow L 71742 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨245437,0⟩ ⟨744791,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01753 {P : Nat → Prop} (L : Laws P) : AtRow P 113214 124416 :=
  makeRow L 113214 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨408035,0⟩ ⟨902255,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01754 {P : Nat → Prop} (L : Laws P) : AtRow P 40638 124416 :=
  makeRow L 40638 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨109850,0⟩ ⟨626693,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01755 {P : Nat → Prop} (L : Laws P) : AtRow P 82110 124416 :=
  makeRow L 82110 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨221951,0⟩ ⟨784157,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01756 {P : Nat → Prop} (L : Laws P) : AtRow P 123582 124416 :=
  makeRow L 123582 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨445402,0⟩ ⟨783799,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01757 {P : Nat → Prop} (L : Laws P) : AtRow P 45246 124416 :=
  makeRow L 45246 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨108716,0⟩ ⟨508989,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01758 {P : Nat → Prop} (L : Laws P) : AtRow P 14142 124416 :=
  makeRow L 14142 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨33982,0⟩ ⟨415677,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01759 {P : Nat → Prop} (L : Laws P) : AtRow P 76350 124416 :=
  makeRow L 76350 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨195901,0⟩ ⟨602301,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01760 {P : Nat → Prop} (L : Laws P) : AtRow P 7230 124416 :=
  makeRow L 7230 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨21448,0⟩ ⟨175529,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01761 {P : Nat → Prop} (L : Laws P) : AtRow P 48702 124416 :=
  makeRow L 48702 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨187444,0⟩ ⟨230825,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01762 {P : Nat → Prop} (L : Laws P) : AtRow P 90174 124416 :=
  makeRow L 90174 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨243748,0⟩ ⟨286121,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01763 {P : Nat → Prop} (L : Laws P) : AtRow P 27966 124416 :=
  makeRow L 27966 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨89596,0⟩ ⟨203177,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01764 {P : Nat → Prop} (L : Laws P) : AtRow P 69438 124416 :=
  makeRow L 69438 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨267250,0⟩ ⟨258473,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01765 {P : Nat → Prop} (L : Laws P) : AtRow P 110910 124416 :=
  makeRow L 110910 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨270124,0⟩ ⟨313769,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01766 {P : Nat → Prop} (L : Laws P) : AtRow P 59070 124416 :=
  makeRow L 59070 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨141931,0⟩ ⟨244649,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01767 {P : Nat → Prop} (L : Laws P) : AtRow P 100542 124416 :=
  makeRow L 100542 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨343964,0⟩ ⟨299945,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01768 {P : Nat → Prop} (L : Laws P) : AtRow P 2046 124416 :=
  makeRow L 2046 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨4919,0⟩ ⟨168617,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01769 {P : Nat → Prop} (L : Laws P) : AtRow P 43518 124416 :=
  makeRow L 43518 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨148882,0⟩ ⟨223913,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01770 {P : Nat → Prop} (L : Laws P) : AtRow P 22782 124416 :=
  makeRow L 22782 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨48659,0⟩ ⟨196265,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01771 {P : Nat → Prop} (L : Laws P) : AtRow P 64254 124416 :=
  makeRow L 64254 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨205849,0⟩ ⟨251561,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01772 {P : Nat → Prop} (L : Laws P) : AtRow P 105726 124416 :=
  makeRow L 105726 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨225806,0⟩ ⟨306857,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01773 {P : Nat → Prop} (L : Laws P) : AtRow P 91902 124416 :=
  makeRow L 91902 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨220817,0⟩ ⟨648957,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01774 {P : Nat → Prop} (L : Laws P) : AtRow P 29694 124416 :=
  makeRow L 29694 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨95132,0⟩ ⟨462333,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01775 {P : Nat → Prop} (L : Laws P) : AtRow P 22206 124416 :=
  makeRow L 22206 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨75973,0⟩ ⟨439869,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01776 {P : Nat → Prop} (L : Laws P) : AtRow P 63678 124416 :=
  makeRow L 63678 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨163388,0⟩ ⟨564285,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01777 {P : Nat → Prop} (L : Laws P) : AtRow P 11838 124416 :=
  makeRow L 11838 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨32002,0⟩ ⟨408765,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01778 {P : Nat → Prop} (L : Laws P) : AtRow P 53310 124416 :=
  makeRow L 53310 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨192137,0⟩ ⟨533181,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01779 {P : Nat → Prop} (L : Laws P) : AtRow P 94782 124416 :=
  makeRow L 94782 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨341605,0⟩ ⟨657597,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01780 {P : Nat → Prop} (L : Laws P) : AtRow P 32574 124416 :=
  makeRow L 32574 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨71485,0⟩ ⟨470973,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01781 {P : Nat → Prop} (L : Laws P) : AtRow P 74046 124416 :=
  makeRow L 74046 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨177914,0⟩ ⟨595389,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01782 {P : Nat → Prop} (L : Laws P) : AtRow P 115518 124416 :=
  makeRow L 115518 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨351286,0⟩ ⟨719805,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01783 {P : Nat → Prop} (L : Laws P) : AtRow P 4926 124416 :=
  makeRow L 4926 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨17758,0⟩ ⟨388029,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01784 {P : Nat → Prop} (L : Laws P) : AtRow P 46398 124416 :=
  makeRow L 46398 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨148645,0⟩ ⟨512445,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01785 {P : Nat → Prop} (L : Laws P) : AtRow P 87870 124416 :=
  makeRow L 87870 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨211129,0⟩ ⟨636861,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01786 {P : Nat → Prop} (L : Laws P) : AtRow P 25662 124416 :=
  makeRow L 25662 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨55558,0⟩ ⟨450237,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01787 {P : Nat → Prop} (L : Laws P) : AtRow P 67134 124416 :=
  makeRow L 67134 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨229673,0⟩ ⟨574653,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01788 {P : Nat → Prop} (L : Laws P) : AtRow P 108606 124416 :=
  makeRow L 108606 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨317774,0⟩ ⟨699069,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01789 {P : Nat → Prop} (L : Laws P) : AtRow P 49854 124416 :=
  makeRow L 49854 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨101071,0⟩ ⟨309815,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01790 {P : Nat → Prop} (L : Laws P) : AtRow P 18750 124416 :=
  makeRow L 18750 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨40595,0⟩ ⟨429501,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01791 {P : Nat → Prop} (L : Laws P) : AtRow P 60222 124416 :=
  makeRow L 60222 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨195565,0⟩ ⟨553917,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01792 {P : Nat → Prop} (L : Laws P) : AtRow P 101694 124416 :=
  makeRow L 101694 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨325792,0⟩ ⟨678333,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01793 {P : Nat → Prop} (L : Laws P) : AtRow P 39486 124416 :=
  makeRow L 39486 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨106736,0⟩ ⟨491709,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01794 {P : Nat → Prop} (L : Laws P) : AtRow P 80958 124416 :=
  makeRow L 80958 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨233690,0⟩ ⟨616125,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01795 {P : Nat → Prop} (L : Laws P) : AtRow P 122430 124416 :=
  makeRow L 122430 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨441250,0⟩ ⟨740541,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01796 {P : Nat → Prop} (L : Laws P) : AtRow P 55038 124416 :=
  makeRow L 55038 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨188293,0⟩ ⟨403773,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01797 {P : Nat → Prop} (L : Laws P) : AtRow P 6654 124416 :=
  makeRow L 6654 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨23986,0⟩ ⟨393213,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01798 {P : Nat → Prop} (L : Laws P) : AtRow P 48126 124416 :=
  makeRow L 48126 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨154181,0⟩ ⟨491343,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01799 {P : Nat → Prop} (L : Laws P) : AtRow P 68862 124416 :=
  makeRow L 68862 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨147074,0⟩ ⟨579837,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01800 {P : Nat → Prop} (L : Laws P) : AtRow P 110334 124416 :=
  makeRow L 110334 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨283097,0⟩ ⟨891319,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01801 {P : Nat → Prop} (L : Laws P) : AtRow P 61950 124416 :=
  makeRow L 61950 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨125593,0⟩ ⟨707611,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01802 {P : Nat → Prop} (L : Laws P) : AtRow P 124158 124416 :=
  makeRow L 124158 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨265172,0⟩ ⟨943807,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01803 {P : Nat → Prop} (L : Laws P) : AtRow P 74406 124416 :=
  makeRow L 74406 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨254551,0⟩ ⟨377453,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01804 {P : Nat → Prop} (L : Laws P) : AtRow P 115878 124416 :=
  makeRow L 115878 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨339050,0⟩ ⟨456185,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01805 {P : Nat → Prop} (L : Laws P) : AtRow P 5286 124416 :=
  makeRow L 5286 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨12877,0⟩ ⟨246233,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01806 {P : Nat → Prop} (L : Laws P) : AtRow P 88230 124416 :=
  makeRow L 88230 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨183785,0⟩ ⟨403697,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01807 {P : Nat → Prop} (L : Laws P) : AtRow P 26022 124416 :=
  makeRow L 26022 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨83368,0⟩ ⟨200585,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01808 {P : Nat → Prop} (L : Laws P) : AtRow P 67494 124416 :=
  makeRow L 67494 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨243257,0⟩ ⟨255881,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01809 {P : Nat → Prop} (L : Laws P) : AtRow P 57126 124416 :=
  makeRow L 57126 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨137260,0⟩ ⟨242057,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01810 {P : Nat → Prop} (L : Laws P) : AtRow P 98598 124416 :=
  makeRow L 98598 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨355358,0⟩ ⟨297353,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01811 {P : Nat → Prop} (L : Laws P) : AtRow P 7878 124416 :=
  makeRow L 7878 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨23960,0⟩ ⟨176393,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01812 {P : Nat → Prop} (L : Laws P) : AtRow P 49350 124416 :=
  makeRow L 49350 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨100049,0⟩ ⟨231689,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01813 {P : Nat → Prop} (L : Laws P) : AtRow P 90822 124416 :=
  makeRow L 90822 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨276187,0⟩ ⟨286985,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01814 {P : Nat → Prop} (L : Laws P) : AtRow P 28614 124416 :=
  makeRow L 28614 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨101956,0⟩ ⟨204041,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01815 {P : Nat → Prop} (L : Laws P) : AtRow P 70086 124416 :=
  makeRow L 70086 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨194654,0⟩ ⟨259337,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01816 {P : Nat → Prop} (L : Laws P) : AtRow P 111558 124416 :=
  makeRow L 111558 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨286237,0⟩ ⟨314633,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01817 {P : Nat → Prop} (L : Laws P) : AtRow P 18246 124416 :=
  makeRow L 18246 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨65764,0⟩ ⟨190217,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01818 {P : Nat → Prop} (L : Laws P) : AtRow P 59718 124416 :=
  makeRow L 59718 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨224164,0⟩ ⟨245513,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01819 {P : Nat → Prop} (L : Laws P) : AtRow P 101190 124416 :=
  makeRow L 101190 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨219067,0⟩ ⟨300809,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01820 {P : Nat → Prop} (L : Laws P) : AtRow P 13062 124416 :=
  makeRow L 13062 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨44690,0⟩ ⟨183305,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01821 {P : Nat → Prop} (L : Laws P) : AtRow P 54534 124416 :=
  makeRow L 54534 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨177094,0⟩ ⟨238601,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01822 {P : Nat → Prop} (L : Laws P) : AtRow P 96006 124416 :=
  makeRow L 96006 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨346016,0⟩ ⟨293897,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01823 {P : Nat → Prop} (L : Laws P) : AtRow P 33798 124416 :=
  makeRow L 33798 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨91361,0⟩ ⟨210953,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01824 {P : Nat → Prop} (L : Laws P) : AtRow P 75270 124416 :=
  makeRow L 75270 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨171671,0⟩ ⟨266249,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01825 {P : Nat → Prop} (L : Laws P) : AtRow P 116742 124416 :=
  makeRow L 116742 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨284327,0⟩ ⟨321545,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01826 {P : Nat → Prop} (L : Laws P) : AtRow P 52230 124416 :=
  makeRow L 52230 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.I]
    ⟨122398,0⟩ ⟨558291,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01827 {P : Nat → Prop} (L : Laws P) : AtRow P 86790 124416 :=
  makeRow L 86790 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨214264,0⟩ ⟨375479,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01828 {P : Nat → Prop} (L : Laws P) : AtRow P 59142 124416 :=
  makeRow L 59142 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨144043,0⟩ ⟨244745,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01829 {P : Nat → Prop} (L : Laws P) : AtRow P 38406 124416 :=
  makeRow L 38406 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨138422,0⟩ ⟨412145,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01830 {P : Nat → Prop} (L : Laws P) : AtRow P 121350 124416 :=
  makeRow L 121350 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨388762,0⟩ ⟨327689,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01831 {P : Nat → Prop} (L : Laws P) : AtRow P 105798 124416 :=
  makeRow L 105798 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨275162,0⟩ ⟨306953,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01832 {P : Nat → Prop} (L : Laws P) : AtRow P 12486 124416 :=
  makeRow L 12486 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨25315,0⟩ ⟨182537,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01833 {P : Nat → Prop} (L : Laws P) : AtRow P 53958 124416 :=
  makeRow L 53958 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.R]
    ⟨164086,0⟩ ⟨267562,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01834 {P : Nat → Prop} (L : Laws P) : AtRow P 74694 124416 :=
  makeRow L 74694 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨269206,0⟩ ⟨265481,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01835 {P : Nat → Prop} (L : Laws P) : AtRow P 116166 124416 :=
  makeRow L 116166 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.R]
    ⟨322633,0⟩ ⟨360874,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01836 {P : Nat → Prop} (L : Laws P) : AtRow P 19398 124416 :=
  makeRow L 19398 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨62996,0⟩ ⟨409535,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01837 {P : Nat → Prop} (L : Laws P) : AtRow P 60870 124416 :=
  makeRow L 60870 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨208243,0⟩ ⟨527633,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01838 {P : Nat → Prop} (L : Laws P) : AtRow P 102342 124416 :=
  makeRow L 102342 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨393886,0⟩ ⟨645731,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01839 {P : Nat → Prop} (L : Laws P) : AtRow P 23718 124416 :=
  makeRow L 23718 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨64114,0⟩ ⟨281225,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01840 {P : Nat → Prop} (L : Laws P) : AtRow P 65190 124416 :=
  makeRow L 65190 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨250900,0⟩ ⟨359957,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01841 {P : Nat → Prop} (L : Laws P) : AtRow P 106662 124416 :=
  makeRow L 106662 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨346370,0⟩ ⟨438689,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01842 {P : Nat → Prop} (L : Laws P) : AtRow P 34086 124416 :=
  makeRow L 34086 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨109202,0⟩ ⟨281783,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01843 {P : Nat → Prop} (L : Laws P) : AtRow P 75558 124416 :=
  makeRow L 75558 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨172328,0⟩ ⟨355511,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01844 {P : Nat → Prop} (L : Laws P) : AtRow P 117030 124416 :=
  makeRow L 117030 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨281192,0⟩ ⟨429239,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01845 {P : Nat → Prop} (L : Laws P) : AtRow P 37542 124416 :=
  makeRow L 37542 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨135308,0⟩ ⟨307469,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01846 {P : Nat → Prop} (L : Laws P) : AtRow P 79014 124416 :=
  makeRow L 79014 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨202736,0⟩ ⟨386201,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01847 {P : Nat → Prop} (L : Laws P) : AtRow P 120486 124416 :=
  makeRow L 120486 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨274795,0⟩ ⟨464933,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01848 {P : Nat → Prop} (L : Laws P) : AtRow P 51366 124416 :=
  makeRow L 51366 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨138848,0⟩ ⟨333713,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01849 {P : Nat → Prop} (L : Laws P) : AtRow P 92838 124416 :=
  makeRow L 92838 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨250949,0⟩ ⟨412445,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01850 {P : Nat → Prop} (L : Laws P) : AtRow P 113574 124416 :=
  makeRow L 113574 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨259031,0⟩ ⟨317321,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01851 {P : Nat → Prop} (L : Laws P) : AtRow P 20262 124416 :=
  makeRow L 20262 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨73030,0⟩ ⟨192905,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01852 {P : Nat → Prop} (L : Laws P) : AtRow P 678 124416 :=
  makeRow L 678 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨2206,0⟩ ⟨237485,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01853 {P : Nat → Prop} (L : Laws P) : AtRow P 42150 124416 :=
  makeRow L 42150 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨102659,0⟩ ⟨316217,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01854 {P : Nat → Prop} (L : Laws P) : AtRow P 83622 124416 :=
  makeRow L 83622 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨174187,0⟩ ⟨394949,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01855 {P : Nat → Prop} (L : Laws P) : AtRow P 11046 124416 :=
  makeRow L 11046 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨30269,0⟩ ⟨406389,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01856 {P : Nat → Prop} (L : Laws P) : AtRow P 52518 124416 :=
  makeRow L 52518 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨168251,0⟩ ⟨530805,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01857 {P : Nat → Prop} (L : Laws P) : AtRow P 93990 124416 :=
  makeRow L 93990 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨254063,0⟩ ⟨655221,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01858 {P : Nat → Prop} (L : Laws P) : AtRow P 24870 124416 :=
  makeRow L 24870 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨75632,0⟩ ⟨566823,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01859 {P : Nat → Prop} (L : Laws P) : AtRow P 14502 124416 :=
  makeRow L 14502 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨55819,0⟩ ⟨263729,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01860 {P : Nat → Prop} (L : Laws P) : AtRow P 55974 124416 :=
  makeRow L 55974 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨134492,0⟩ ⟨342461,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01861 {P : Nat → Prop} (L : Laws P) : AtRow P 90534 124416 :=
  makeRow L 90534 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨220498,0⟩ ⟨679351,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01862 {P : Nat → Prop} (L : Laws P) : AtRow P 28326 124416 :=
  makeRow L 28326 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨61325,0⟩ ⟨289973,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01863 {P : Nat → Prop} (L : Laws P) : AtRow P 69798 124416 :=
  makeRow L 69798 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨141503,0⟩ ⟨368705,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01864 {P : Nat → Prop} (L : Laws P) : AtRow P 111270 124416 :=
  makeRow L 111270 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨428248,0⟩ ⟨447437,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01865 {P : Nat → Prop} (L : Laws P) : AtRow P 121638 124416 :=
  makeRow L 121638 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨416134,0⟩ ⟨777655,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01866 {P : Nat → Prop} (L : Laws P) : AtRow P 1542 124416 :=
  makeRow L 1542 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨3215,0⟩ ⟨318833,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01867 {P : Nat → Prop} (L : Laws P) : AtRow P 84486 124416 :=
  makeRow L 84486 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨270664,0⟩ ⟨705047,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01868 {P : Nat → Prop} (L : Laws P) : AtRow P 22278 124416 :=
  makeRow L 22278 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨57164,0⟩ ⟨495095,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01869 {P : Nat → Prop} (L : Laws P) : AtRow P 63750 124416 :=
  makeRow L 63750 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨199190,0⟩ ⟨476297,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01870 {P : Nat → Prop} (L : Laws P) : AtRow P 98310 124416 :=
  makeRow L 98310 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨269366,0⟩ ⟨703927,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01871 {P : Nat → Prop} (L : Laws P) : AtRow P 36102 124416 :=
  makeRow L 36102 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨130118,0⟩ ⟨507319,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01872 {P : Nat → Prop} (L : Laws P) : AtRow P 49926 124416 :=
  makeRow L 49926 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨113869,0⟩ ⟨523029,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01873 {P : Nat → Prop} (L : Laws P) : AtRow P 112134 124416 :=
  makeRow L 112134 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨303107,0⟩ ⟨709653,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01874 {P : Nat → Prop} (L : Laws P) : AtRow P 3270 124416 :=
  makeRow L 3270 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨11345,0⟩ ⟨383061,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01875 {P : Nat → Prop} (L : Laws P) : AtRow P 65478 124416 :=
  makeRow L 65478 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨252008,0⟩ ⟨569685,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01876 {P : Nat → Prop} (L : Laws P) : AtRow P 96582 124416 :=
  makeRow L 96582 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨223283,0⟩ ⟨662997,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01877 {P : Nat → Prop} (L : Laws P) : AtRow P 110406 124416 :=
  makeRow L 110406 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨298436,0⟩ ⟨594395,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01878 {P : Nat → Prop} (L : Laws P) : AtRow P 17094 124416 :=
  makeRow L 17094 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨65794,0⟩ ⟨358199,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01879 {P : Nat → Prop} (L : Laws P) : AtRow P 37830 124416 :=
  makeRow L 37830 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨145600,0⟩ ⟨547583,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01880 {P : Nat → Prop} (L : Laws P) : AtRow P 79302 124416 :=
  makeRow L 79302 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨271300,0⟩ ⟨515663,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01881 {P : Nat → Prop} (L : Laws P) : AtRow P 82758 124416 :=
  makeRow L 82758 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨223702,0⟩ ⟨654775,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01882 {P : Nat → Prop} (L : Laws P) : AtRow P 11478 124416 :=
  makeRow L 11478 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨36775,0⟩ ⟨458645,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01883 {P : Nat → Prop} (L : Laws P) : AtRow P 52950 124416 :=
  makeRow L 52950 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨113090,0⟩ ⟨598613,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01884 {P : Nat → Prop} (L : Laws P) : AtRow P 94422 124416 :=
  makeRow L 94422 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨272554,0⟩ ⟨738581,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01885 {P : Nat → Prop} (L : Laws P) : AtRow P 32214 124416 :=
  makeRow L 32214 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨103205,0⟩ ⟨495031,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01886 {P : Nat → Prop} (L : Laws P) : AtRow P 73686 124416 :=
  makeRow L 73686 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨177049,0⟩ ⟨752173,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01887 {P : Nat → Prop} (L : Laws P) : AtRow P 4566 124416 :=
  makeRow L 4566 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨13889,0⟩ ⟨367299,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01888 {P : Nat → Prop} (L : Laws P) : AtRow P 46038 124416 :=
  makeRow L 46038 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨141913,0⟩ ⟨511365,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01889 {P : Nat → Prop} (L : Laws P) : AtRow P 25302 124416 :=
  makeRow L 25302 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨54041,0⟩ ⟨505301,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01890 {P : Nat → Prop} (L : Laws P) : AtRow P 66774 124416 :=
  makeRow L 66774 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨213922,0⟩ ⟨645269,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01891 {P : Nat → Prop} (L : Laws P) : AtRow P 108246 124416 :=
  makeRow L 108246 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨231188,0⟩ ⟨785237,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01892 {P : Nat → Prop} (L : Laws P) : AtRow P 18390 124416 :=
  makeRow L 18390 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨55927,0⟩ ⟨253879,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01893 {P : Nat → Prop} (L : Laws P) : AtRow P 59862 124416 :=
  makeRow L 59862 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨143834,0⟩ ⟨621941,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01894 {P : Nat → Prop} (L : Laws P) : AtRow P 80598 124416 :=
  makeRow L 80598 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨172139,0⟩ ⟨691925,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01895 {P : Nat → Prop} (L : Laws P) : AtRow P 122070 124416 :=
  makeRow L 122070 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨391069,0⟩ ⟨831893,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01896 {P : Nat → Prop} (L : Laws P) : AtRow P 2838 124416 :=
  makeRow L 2838 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨5756,0⟩ ⟨429485,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01897 {P : Nat → Prop} (L : Laws P) : AtRow P 44310 124416 :=
  makeRow L 44310 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨143894,0⟩ ⟨569453,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01898 {P : Nat → Prop} (L : Laws P) : AtRow P 65046 124416 :=
  makeRow L 65046 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨197804,0⟩ ⟨639437,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01899 {P : Nat → Prop} (L : Laws P) : AtRow P 106518 124416 :=
  makeRow L 106518 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨383902,0⟩ ⟨779405,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01900 {P : Nat → Prop} (L : Laws P) : AtRow P 33942 124416 :=
  makeRow L 33942 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨116122,0⟩ ⟨534461,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01901 {P : Nat → Prop} (L : Laws P) : AtRow P 75414 124416 :=
  makeRow L 75414 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨241601,0⟩ ⟨674429,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01902 {P : Nat → Prop} (L : Laws P) : AtRow P 47766 124416 :=
  makeRow L 47766 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨96838,0⟩ ⟨544183,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01903 {P : Nat → Prop} (L : Laws P) : AtRow P 89238 124416 :=
  makeRow L 89238 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨309457,0⟩ ⟨270407,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01904 {P : Nat → Prop} (L : Laws P) : AtRow P 16662 124416 :=
  makeRow L 16662 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨50672,0⟩ ⟨445879,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01905 {P : Nat → Prop} (L : Laws P) : AtRow P 37398 124416 :=
  makeRow L 37398 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨134789,0⟩ ⟨460793,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01906 {P : Nat → Prop} (L : Laws P) : AtRow P 78870 124416 :=
  makeRow L 78870 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨284257,0⟩ ⟨642487,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01907 {P : Nat → Prop} (L : Laws P) : AtRow P 120342 124416 :=
  makeRow L 120342 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨329732,0⟩ ⟨696989,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01908 {P : Nat → Prop} (L : Laws P) : AtRow P 9750 124416 :=
  makeRow L 9750 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨31666,0⟩ ⟨382061,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01909 {P : Nat → Prop} (L : Laws P) : AtRow P 51222 124416 :=
  makeRow L 51222 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨131428,0⟩ ⟨500159,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01910 {P : Nat → Prop} (L : Laws P) : AtRow P 92694 124416 :=
  makeRow L 92694 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨361622,0⟩ ⟨618257,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01911 {P : Nat → Prop} (L : Laws P) : AtRow P 113430 124416 :=
  makeRow L 113430 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨388054,0⟩ ⟨903075,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01912 {P : Nat → Prop} (L : Laws P) : AtRow P 534 124416 :=
  makeRow L 534 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨1085,0⟩ ⟨355817,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01913 {P : Nat → Prop} (L : Laws P) : AtRow P 42006 124416 :=
  makeRow L 42006 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨100931,0⟩ ⟨473915,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01914 {P : Nat → Prop} (L : Laws P) : AtRow P 62742 124416 :=
  makeRow L 62742 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨169598,0⟩ ⟨561477,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01915 {P : Nat → Prop} (L : Laws P) : AtRow P 93846 124416 :=
  makeRow L 93846 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨300650,0⟩ ⟨654789,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01916 {P : Nat → Prop} (L : Laws P) : AtRow P 24726 124416 :=
  makeRow L 24726 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨66839,0⟩ ⟨198857,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01917 {P : Nat → Prop} (L : Laws P) : AtRow P 66198 124416 :=
  makeRow L 66198 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨178940,0⟩ ⟨254153,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01918 {P : Nat → Prop} (L : Laws P) : AtRow P 107670 124416 :=
  makeRow L 107670 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨388054,0⟩ ⟨309449,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01919 {P : Nat → Prop} (L : Laws P) : AtRow P 14358 124416 :=
  makeRow L 14358 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨32749,0⟩ ⟨185033,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01920 {P : Nat → Prop} (L : Laws P) : AtRow P 55830 124416 :=
  makeRow L 55830 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨143251,0⟩ ⟨240329,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01921 {P : Nat → Prop} (L : Laws P) : AtRow P 76566 124416 :=
  makeRow L 76566 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨206965,0⟩ ⟨267977,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01922 {P : Nat → Prop} (L : Laws P) : AtRow P 118038 124416 :=
  makeRow L 118038 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨272885,0⟩ ⟨323273,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01923 {P : Nat → Prop} (L : Laws P) : AtRow P 16086 124416 :=
  makeRow L 16086 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨34358,0⟩ ⟨421509,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01924 {P : Nat → Prop} (L : Laws P) : AtRow P 78294 124416 :=
  makeRow L 78294 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨211636,0⟩ ⟨608133,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01925 {P : Nat → Prop} (L : Laws P) : AtRow P 9174 124416 :=
  makeRow L 9174 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨33520,0⟩ ⟨178121,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01926 {P : Nat → Prop} (L : Laws P) : AtRow P 50646 124416 :=
  makeRow L 50646 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨162254,0⟩ ⟨233417,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01927 {P : Nat → Prop} (L : Laws P) : AtRow P 92118 124416 :=
  makeRow L 92118 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨354538,0⟩ ⟨288713,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01928 {P : Nat → Prop} (L : Laws P) : AtRow P 29910 124416 :=
  makeRow L 29910 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨95824,0⟩ ⟨205769,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01929 {P : Nat → Prop} (L : Laws P) : AtRow P 71382 124416 :=
  makeRow L 71382 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨152456,0⟩ ⟨261065,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01930 {P : Nat → Prop} (L : Laws P) : AtRow P 112854 124416 :=
  makeRow L 112854 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨406738,0⟩ ⟨316361,165888⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01931 {P : Nat → Prop} (L : Laws P) : AtRow P 1686 124416 :=
  makeRow L 1686 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨5405,0⟩ ⟨224183,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01932 {P : Nat → Prop} (L : Laws P) : AtRow P 84630 124416 :=
  makeRow L 84630 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨171572,0⟩ ⟨371639,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01933 {P : Nat → Prop} (L : Laws P) : AtRow P 32790 124416 :=
  makeRow L 32790 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨99716,0⟩ ⟨447671,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01934 {P : Nat → Prop} (L : Laws P) : AtRow P 74262 124416 :=
  makeRow L 74262 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨200737,0⟩ ⟨565769,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01935 {P : Nat → Prop} (L : Laws P) : AtRow P 115734 124416 :=
  makeRow L 115734 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨278078,0⟩ ⟨683867,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01936 {P : Nat → Prop} (L : Laws P) : AtRow P 5142 124416 :=
  makeRow L 5142 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨10427,0⟩ ⟨368939,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01937 {P : Nat → Prop} (L : Laws P) : AtRow P 46614 124416 :=
  makeRow L 46614 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨159473,0⟩ ⟨487037,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01938 {P : Nat → Prop} (L : Laws P) : AtRow P 88086 124416 :=
  makeRow L 88086 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨257734,0⟩ ⟨605135,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01939 {P : Nat → Prop} (L : Laws P) : AtRow P 25878 124416 :=
  makeRow L 25878 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨78697,0⟩ ⟨507245,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01940 {P : Nat → Prop} (L : Laws P) : AtRow P 67350 124416 :=
  makeRow L 67350 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨215767,0⟩ ⟨340919,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01941 {P : Nat → Prop} (L : Laws P) : AtRow P 56982 124416 :=
  makeRow L 56982 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨182552,0⟩ ⟨612221,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01942 {P : Nat → Prop} (L : Laws P) : AtRow P 98454 124416 :=
  makeRow L 98454 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨354839,0⟩ ⟨396215,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01943 {P : Nat → Prop} (L : Laws P) : AtRow P 70806 124416 :=
  makeRow L 70806 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨229934,0⟩ ⟨585669,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01944 {P : Nat → Prop} (L : Laws P) : AtRow P 18966 124416 :=
  makeRow L 18966 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨49330,0⟩ ⟨408305,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01945 {P : Nat → Prop} (L : Laws P) : AtRow P 101910 124416 :=
  makeRow L 101910 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨397576,0⟩ ⟨644501,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01946 {P : Nat → Prop} (L : Laws P) : AtRow P 39702 124416 :=
  makeRow L 39702 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨143093,0⟩ ⟨492357,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01947 {P : Nat → Prop} (L : Laws P) : AtRow P 81174 124416 :=
  makeRow L 81174 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨277705,0⟩ ⟨260201,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01948 {P : Nat → Prop} (L : Laws P) : AtRow P 55254 124416 :=
  makeRow L 55254 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨201862,0⟩ ⟨539013,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01949 {P : Nat → Prop} (L : Laws P) : AtRow P 6870 124416 :=
  makeRow L 6870 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨14675,0⟩ ⟨233399,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01950 {P : Nat → Prop} (L : Laws P) : AtRow P 48342 124416 :=
  makeRow L 48342 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨154873,0⟩ ⟨307127,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01951 {P : Nat → Prop} (L : Laws P) : AtRow P 20694 124416 :=
  makeRow L 20694 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨79651,0⟩ ⟨171983,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01952 {P : Nat → Prop} (L : Laws P) : AtRow P 62166 124416 :=
  makeRow L 62166 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨132773,0⟩ ⟨708431,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01953 {P : Nat → Prop} (L : Laws P) : AtRow P 103638 124416 :=
  makeRow L 103638 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨332020,0⟩ ⟨769685,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01954 {P : Nat → Prop} (L : Laws P) : AtRow P 41430 124416 :=
  makeRow L 41430 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨149321,0⟩ ⟨559733,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01955 {P : Nat → Prop} (L : Laws P) : AtRow P 82902 124416 :=
  makeRow L 82902 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨319069,0⟩ ⟨245711,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01956 {P : Nat → Prop} (L : Laws P) : AtRow P 21654 124416 :=
  makeRow L 21654 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨70322,0⟩ ⟨438213,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01957 {P : Nat → Prop} (L : Laws P) : AtRow P 63126 124416 :=
  makeRow L 63126 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨202235,0⟩ ⟨562629,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01958 {P : Nat → Prop} (L : Laws P) : AtRow P 104598 124416 :=
  makeRow L 104598 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨282737,0⟩ ⟨687045,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01959 {P : Nat → Prop} (L : Laws P) : AtRow P 45846 124416 :=
  makeRow L 45846 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨148882,0⟩ ⟨574637,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01960 {P : Nat → Prop} (L : Laws P) : AtRow P 66582 124416 :=
  makeRow L 66582 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨159980,0⟩ ⟨603651,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01961 {P : Nat → Prop} (L : Laws P) : AtRow P 108054 124416 :=
  makeRow L 108054 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨369662,0⟩ ⟨784589,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01962 {P : Nat → Prop} (L : Laws P) : AtRow P 76950 124416 :=
  makeRow L 76950 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨263254,0⟩ ⟨679613,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01963 {P : Nat → Prop} (L : Laws P) : AtRow P 7830 124416 :=
  makeRow L 7830 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨25088,0⟩ ⟨396741,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01964 {P : Nat → Prop} (L : Laws P) : AtRow P 49302 124416 :=
  makeRow L 49302 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨177692,0⟩ ⟨521157,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01965 {P : Nat → Prop} (L : Laws P) : AtRow P 18198 124416 :=
  makeRow L 18198 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨58303,0⟩ ⟨427845,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01966 {P : Nat → Prop} (L : Laws P) : AtRow P 59670 124416 :=
  makeRow L 59670 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨215059,0⟩ ⟨552261,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01967 {P : Nat → Prop} (L : Laws P) : AtRow P 101142 124416 :=
  makeRow L 101142 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨346016,0⟩ ⟨676677,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01968 {P : Nat → Prop} (L : Laws P) : AtRow P 38934 124416 :=
  makeRow L 38934 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨142240,0⟩ ⟨490053,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01969 {P : Nat → Prop} (L : Laws P) : AtRow P 80406 124416 :=
  makeRow L 80406 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨244513,0⟩ ⟨614469,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01970 {P : Nat → Prop} (L : Laws P) : AtRow P 121878 124416 :=
  makeRow L 121878 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨277970,0⟩ ⟨738885,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01971 {P : Nat → Prop} (L : Laws P) : AtRow P 13014 124416 :=
  makeRow L 13014 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨27797,0⟩ ⟨412293,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01972 {P : Nat → Prop} (L : Laws P) : AtRow P 54486 124416 :=
  makeRow L 54486 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨174556,0⟩ ⟨536709,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01973 {P : Nat → Prop} (L : Laws P) : AtRow P 95958 124416 :=
  makeRow L 95958 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨204944,0⟩ ⟨661125,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01974 {P : Nat → Prop} (L : Laws P) : AtRow P 33750 124416 :=
  makeRow L 33750 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨86599,0⟩ ⟨474501,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01975 {P : Nat → Prop} (L : Laws P) : AtRow P 75222 124416 :=
  makeRow L 75222 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨240986,0⟩ ⟨598917,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01976 {P : Nat → Prop} (L : Laws P) : AtRow P 116694 124416 :=
  makeRow L 116694 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨315433,0⟩ ⟨723333,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01977 {P : Nat → Prop} (L : Laws P) : AtRow P 6102 124416 :=
  makeRow L 6102 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨18560,0⟩ ⟨391557,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01978 {P : Nat → Prop} (L : Laws P) : AtRow P 47574 124416 :=
  makeRow L 47574 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨96449,0⟩ ⟨611523,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01979 {P : Nat → Prop} (L : Laws P) : AtRow P 89046 124416 :=
  makeRow L 89046 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨320932,0⟩ ⟨758979,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01980 {P : Nat → Prop} (L : Laws P) : AtRow P 26838 124416 :=
  makeRow L 26838 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨64487,0⟩ ⟨453765,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01981 {P : Nat → Prop} (L : Laws P) : AtRow P 68310 124416 :=
  makeRow L 68310 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨145895,0⟩ ⟨578181,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01982 {P : Nat → Prop} (L : Laws P) : AtRow P 109782 124416 :=
  makeRow L 109782 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨351703,0⟩ ⟨702597,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01983 {P : Nat → Prop} (L : Laws P) : AtRow P 19926 124416 :=
  makeRow L 19926 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨63839,0⟩ ⟨513219,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01984 {P : Nat → Prop} (L : Laws P) : AtRow P 61398 124416 :=
  makeRow L 61398 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨221287,0⟩ ⟨627125,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01985 {P : Nat → Prop} (L : Laws P) : AtRow P 82134 124416 :=
  makeRow L 82134 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨296021,0⟩ ⟨367201,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01986 {P : Nat → Prop} (L : Laws P) : AtRow P 123606 124416 :=
  makeRow L 123606 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨263993,0⟩ ⟨837077,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01987 {P : Nat → Prop} (L : Laws P) : AtRow P 10710 124416 :=
  makeRow L 10710 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨25736,0⟩ ⟨405381,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01988 {P : Nat → Prop} (L : Laws P) : AtRow P 52182 124416 :=
  makeRow L 52182 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨142979,0⟩ ⟨529797,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01989 {P : Nat → Prop} (L : Laws P) : AtRow P 93654 124416 :=
  makeRow L 93654 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨300035,0⟩ ⟨654213,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01990 {P : Nat → Prop} (L : Laws P) : AtRow P 31446 124416 :=
  makeRow L 31446 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨67163,0⟩ ⟨467589,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01991 {P : Nat → Prop} (L : Laws P) : AtRow P 72918 124416 :=
  makeRow L 72918 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨233605,0⟩ ⟨592005,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01992 {P : Nat → Prop} (L : Laws P) : AtRow P 114390 124416 :=
  makeRow L 114390 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨244310,0⟩ ⟨716421,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01993 {P : Nat → Prop} (L : Laws P) : AtRow P 3798 124416 :=
  makeRow L 3798 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨8114,0⟩ ⟨486817,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01994 {P : Nat → Prop} (L : Laws P) : AtRow P 24534 124416 :=
  makeRow L 24534 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨58951,0⟩ ⟨565549,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01995 {P : Nat → Prop} (L : Laws P) : AtRow P 66006 124416 :=
  makeRow L 66006 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨178421,0⟩ ⟨723013,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01996 {P : Nat → Prop} (L : Laws P) : AtRow P 59094 124416 :=
  makeRow L 59094 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨126212,0⟩ ⟨619349,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01997 {P : Nat → Prop} (L : Laws P) : AtRow P 100566 124416 :=
  makeRow L 100566 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨241634,0⟩ ⟨533293,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01998 {P : Nat → Prop} (L : Laws P) : AtRow P 38358 124416 :=
  makeRow L 38358 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨122888,0⟩ ⟨385837,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01999 {P : Nat → Prop} (L : Laws P) : AtRow P 121302 124416 :=
  makeRow L 121302 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨437185,0⟩ ⟨829301,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02000 {P : Nat → Prop} (L : Laws P) : AtRow P 43542 124416 :=
  makeRow L 43542 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨132412,0⟩ ⟨398125,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02001 {P : Nat → Prop} (L : Laws P) : AtRow P 53910 124416 :=
  makeRow L 53910 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.D,.I,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨129533,0⟩ ⟨677085,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02002 {P : Nat → Prop} (L : Laws P) : AtRow P 26262 124416 :=
  makeRow L 26262 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨84137,0⟩ ⟨452037,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02003 {P : Nat → Prop} (L : Laws P) : AtRow P 67734 124416 :=
  makeRow L 67734 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨162748,0⟩ ⟨576453,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02004 {P : Nat → Prop} (L : Laws P) : AtRow P 109206 124416 :=
  makeRow L 109206 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨393590,0⟩ ⟨700869,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02005 {P : Nat → Prop} (L : Laws P) : AtRow P 81558 124416 :=
  makeRow L 81558 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨261284,0⟩ ⟨260687,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02006 {P : Nat → Prop} (L : Laws P) : AtRow P 1494 124416 :=
  makeRow L 1494 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨4790,0⟩ ⟨377733,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02007 {P : Nat → Prop} (L : Laws P) : AtRow P 84438 124416 :=
  makeRow L 84438 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨202883,0⟩ ⟨352443,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02008 {P : Nat → Prop} (L : Laws P) : AtRow P 22230 124416 :=
  makeRow L 22230 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨47480,0⟩ ⟨556799,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02009 {P : Nat → Prop} (L : Laws P) : AtRow P 63702 124416 :=
  makeRow L 63702 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨229591,0⟩ ⟨564357,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02010 {P : Nat → Prop} (L : Laws P) : AtRow P 105174 124416 :=
  makeRow L 105174 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨224627,0⟩ ⟨774869,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02011 {P : Nat → Prop} (L : Laws P) : AtRow P 15318 124416 :=
  makeRow L 15318 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨46585,0⟩ ⟨530557,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02012 {P : Nat → Prop} (L : Laws P) : AtRow P 56790 124416 :=
  makeRow L 56790 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨181937,0⟩ ⟨688021,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02013 {P : Nat → Prop} (L : Laws P) : AtRow P 98262 124416 :=
  makeRow L 98262 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨236098,0⟩ ⟨845485,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02014 {P : Nat → Prop} (L : Laws P) : AtRow P 36054 124416 :=
  makeRow L 36054 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨115507,0⟩ ⟨609289,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02015 {P : Nat → Prop} (L : Laws P) : AtRow P 77526 124416 :=
  makeRow L 77526 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨165578,0⟩ ⟨766753,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02016 {P : Nat → Prop} (L : Laws P) : AtRow P 118998 124416 :=
  makeRow L 118998 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨321661,0⟩ ⟨924217,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02017 {P : Nat → Prop} (L : Laws P) : AtRow P 8406 124416 :=
  makeRow L 8406 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨19175,0⟩ ⟨314839,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02018 {P : Nat → Prop} (L : Laws P) : AtRow P 91350 124416 :=
  makeRow L 91350 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.R,.H]
    ⟨292654,0⟩ ⟨728213,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02019 {P : Nat → Prop} (L : Laws P) : AtRow P 29142 124416 :=
  makeRow L 29142 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨89833,0⟩ ⟨545987,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02020 {P : Nat → Prop} (L : Laws P) : AtRow P 112086 124416 :=
  makeRow L 112086 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨359084,0⟩ ⟨673479,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02021 {P : Nat → Prop} (L : Laws P) : AtRow P 44694 124416 :=
  makeRow L 44694 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.R,.H]
    ⟨143186,0⟩ ⟨570749,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02022 {P : Nat → Prop} (L : Laws P) : AtRow P 86166 124416 :=
  makeRow L 86166 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨221087,0⟩ ⟨499159,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02023 {P : Nat → Prop} (L : Laws P) : AtRow P 48150 124416 :=
  makeRow L 48150 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨173540,0⟩ ⟨517701,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02024 {P : Nat → Prop} (L : Laws P) : AtRow P 110358 124416 :=
  makeRow L 110358 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨353548,0⟩ ⟨704325,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02025 {P : Nat → Prop} (L : Laws P) : AtRow P 17046 124416 :=
  makeRow L 17046 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨59923,0⟩ ⟨424389,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02026 {P : Nat → Prop} (L : Laws P) : AtRow P 58518 124416 :=
  makeRow L 58518 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨210907,0⟩ ⟨617405,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02027 {P : Nat → Prop} (L : Laws P) : AtRow P 113814 124416 :=
  makeRow L 113814 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨328529,0⟩ ⟨402015,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02028 {P : Nat → Prop} (L : Laws P) : AtRow P 20502 124416 :=
  makeRow L 20502 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨63200,0⟩ ⟨183413,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02029 {P : Nat → Prop} (L : Laws P) : AtRow P 61974 124416 :=
  makeRow L 61974 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨167522,0⟩ ⟨235901,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02030 {P : Nat → Prop} (L : Laws P) : AtRow P 103446 124416 :=
  makeRow L 103446 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨279623,0⟩ ⟨288389,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02031 {P : Nat → Prop} (L : Laws P) : AtRow P 41238 124416 :=
  makeRow L 41238 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨158717,0⟩ ⟨209657,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02032 {P : Nat → Prop} (L : Laws P) : AtRow P 82710 124416 :=
  makeRow L 82710 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨198731,0⟩ ⟨262145,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02033 {P : Nat → Prop} (L : Laws P) : AtRow P 124182 124416 :=
  makeRow L 124182 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨251755,0⟩ ⟨314633,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02034 {P : Nat → Prop} (L : Laws P) : AtRow P 62406 124416 :=
  makeRow L 62406 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨189776,0⟩ ⟨532007,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02035 {P : Nat → Prop} (L : Laws P) : AtRow P 52038 124416 :=
  makeRow L 52038 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨150212,0⟩ ⟨529365,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02036 {P : Nat → Prop} (L : Laws P) : AtRow P 55494 124416 :=
  makeRow L 55494 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨200008,0⟩ ⟨607199,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02037 {P : Nat → Prop} (L : Laws P) : AtRow P 117702 124416 :=
  makeRow L 117702 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨238618,0⟩ ⟨817151,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02038 {P : Nat → Prop} (L : Laws P) : AtRow P 53766 124416 :=
  makeRow L 53766 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨172249,0⟩ ⟨676539,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02039 {P : Nat → Prop} (L : Laws P) : AtRow P 115974 124416 :=
  makeRow L 115974 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨423685,0⟩ ⟨912735,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02040 {P : Nat → Prop} (L : Laws P) : AtRow P 5382 124416 :=
  makeRow L 5382 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨13111,0⟩ ⟨389397,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02041 {P : Nat → Prop} (L : Laws P) : AtRow P 67590 124416 :=
  makeRow L 67590 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨205540,0⟩ ⟨576021,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02042 {P : Nat → Prop} (L : Laws P) : AtRow P 21798 124416 :=
  makeRow L 21798 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨69836,0⟩ ⟨370107,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02043 {P : Nat → Prop} (L : Laws P) : AtRow P 63270 124416 :=
  makeRow L 63270 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨128269,0⟩ ⟨500499,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02044 {P : Nat → Prop} (L : Laws P) : AtRow P 11430 124416 :=
  makeRow L 11430 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨41761,0⟩ ⟨257897,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02045 {P : Nat → Prop} (L : Laws P) : AtRow P 52902 124416 :=
  makeRow L 52902 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨174139,0⟩ ⟨336629,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02046 {P : Nat → Prop} (L : Laws P) : AtRow P 94374 124416 :=
  makeRow L 94374 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨242147,0⟩ ⟨415361,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02047 {P : Nat → Prop} (L : Laws P) : AtRow P 45990 124416 :=
  makeRow L 45990 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨139856,0⟩ ⟨323507,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02048 {P : Nat → Prop} (L : Laws P) : AtRow P 25254 124416 :=
  makeRow L 25254 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨68266,0⟩ ⟨284141,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02049 {P : Nat → Prop} (L : Laws P) : AtRow P 66726 124416 :=
  makeRow L 66726 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨216685,0⟩ ⟨362873,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02050 {P : Nat → Prop} (L : Laws P) : AtRow P 108198 124416 :=
  makeRow L 108198 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨375206,0⟩ ⟨441605,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02051 {P : Nat → Prop} (L : Laws P) : AtRow P 49446 124416 :=
  makeRow L 49446 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨178211,0⟩ ⟨495101,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02052 {P : Nat → Prop} (L : Laws P) : AtRow P 90918 124416 :=
  makeRow L 90918 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨245759,0⟩ ⟨646005,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02053 {P : Nat → Prop} (L : Laws P) : AtRow P 18342 124416 :=
  makeRow L 18342 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨66110,0⟩ ⟨214138,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02054 {P : Nat → Prop} (L : Laws P) : AtRow P 59814 124416 :=
  makeRow L 59814 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨215578,0⟩ ⟨552693,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02055 {P : Nat → Prop} (L : Laws P) : AtRow P 101286 124416 :=
  makeRow L 101286 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨292367,0⟩ ⟨428483,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02056 {P : Nat → Prop} (L : Laws P) : AtRow P 39078 124416 :=
  makeRow L 39078 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨96476,0⟩ ⟨310385,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02057 {P : Nat → Prop} (L : Laws P) : AtRow P 80550 124416 :=
  makeRow L 80550 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨193541,0⟩ ⟨389117,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02058 {P : Nat → Prop} (L : Laws P) : AtRow P 122022 124416 :=
  makeRow L 122022 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨247376,0⟩ ⟨467849,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02059 {P : Nat → Prop} (L : Laws P) : AtRow P 2214 124416 :=
  makeRow L 2214 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨5684,0⟩ ⟨240401,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02060 {P : Nat → Prop} (L : Laws P) : AtRow P 43686 124416 :=
  makeRow L 43686 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨132850,0⟩ ⟨319133,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02061 {P : Nat → Prop} (L : Laws P) : AtRow P 85158 124416 :=
  makeRow L 85158 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨172642,0⟩ ⟨397865,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02062 {P : Nat → Prop} (L : Laws P) : AtRow P 54054 124416 :=
  makeRow L 54054 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨166622,0⟩ ⟨508225,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02063 {P : Nat → Prop} (L : Laws P) : AtRow P 26406 124416 :=
  makeRow L 26406 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨71380,0⟩ ⟨536259,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02064 {P : Nat → Prop} (L : Laws P) : AtRow P 16038 124416 :=
  makeRow L 16038 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨32516,0⟩ ⟨266645,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02065 {P : Nat → Prop} (L : Laws P) : AtRow P 57510 124416 :=
  makeRow L 57510 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨221342,0⟩ ⟨345377,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02066 {P : Nat → Prop} (L : Laws P) : AtRow P 78246 124416 :=
  makeRow L 78246 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨282008,0⟩ ⟨720579,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02067 {P : Nat → Prop} (L : Laws P) : AtRow P 119718 124416 :=
  makeRow L 119718 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨437363,0⟩ ⟨868035,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02068 {P : Nat → Prop} (L : Laws P) : AtRow P 9126 124416 :=
  makeRow L 9126 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨35128,0⟩ ⟨400629,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02069 {P : Nat → Prop} (L : Laws P) : AtRow P 50598 124416 :=
  makeRow L 50598 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨162100,0⟩ ⟨525045,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02070 {P : Nat → Prop} (L : Laws P) : AtRow P 92070 124416 :=
  makeRow L 92070 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨248873,0⟩ ⟨649461,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02071 {P : Nat → Prop} (L : Laws P) : AtRow P 29862 124416 :=
  makeRow L 29862 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨98300,0⟩ ⟨292889,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02072 {P : Nat → Prop} (L : Laws P) : AtRow P 71334 124416 :=
  makeRow L 71334 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨144617,0⟩ ⟨371621,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02073 {P : Nat → Prop} (L : Laws P) : AtRow P 112806 124416 :=
  makeRow L 112806 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨343039,0⟩ ⟨450353,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02074 {P : Nat → Prop} (L : Laws P) : AtRow P 40230 124416 :=
  makeRow L 40230 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨128885,0⟩ ⟨493941,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02075 {P : Nat → Prop} (L : Laws P) : AtRow P 123174 124416 :=
  makeRow L 123174 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨355547,0⟩ ⟨742773,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02076 {P : Nat → Prop} (L : Laws P) : AtRow P 1350 124416 :=
  makeRow L 1350 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨4109,0⟩ ⟨377301,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02077 {P : Nat → Prop} (L : Laws P) : AtRow P 42822 124416 :=
  makeRow L 42822 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨86815,0⟩ ⟨501717,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02078 {P : Nat → Prop} (L : Laws P) : AtRow P 84294 124416 :=
  makeRow L 84294 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨230963,0⟩ ⟨626133,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02079 {P : Nat → Prop} (L : Laws P) : AtRow P 25542 124416 :=
  makeRow L 25542 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨92059,0⟩ ⟨427031,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02080 {P : Nat → Prop} (L : Laws P) : AtRow P 67014 124416 :=
  makeRow L 67014 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨229262,0⟩ ⟨545129,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02081 {P : Nat → Prop} (L : Laws P) : AtRow P 108486 124416 :=
  makeRow L 108486 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨423229,0⟩ ⟨663227,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02082 {P : Nat → Prop} (L : Laws P) : AtRow P 28998 124416 :=
  makeRow L 28998 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨62780,0⟩ ⟨345183,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02083 {P : Nat → Prop} (L : Laws P) : AtRow P 70470 124416 :=
  makeRow L 70470 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨190487,0⟩ ⟨692931,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02084 {P : Nat → Prop} (L : Laws P) : AtRow P 60102 124416 :=
  makeRow L 60102 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨205616,0⟩ ⟨369037,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02085 {P : Nat → Prop} (L : Laws P) : AtRow P 101574 124416 :=
  makeRow L 101574 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨347494,0⟩ ⟨803523,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02086 {P : Nat → Prop} (L : Laws P) : AtRow P 39366 124416 :=
  makeRow L 39366 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨134677,0⟩ ⟨582339,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02087 {P : Nat → Prop} (L : Laws P) : AtRow P 106758 124416 :=
  makeRow L 106758 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨390017,0⟩ ⟨658307,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02088 {P : Nat → Prop} (L : Laws P) : AtRow P 16902 124416 :=
  makeRow L 16902 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨54151,0⟩ ⟨423957,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02089 {P : Nat → Prop} (L : Laws P) : AtRow P 58374 124416 :=
  makeRow L 58374 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨210388,0⟩ ⟨548373,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02090 {P : Nat → Prop} (L : Laws P) : AtRow P 99846 124416 :=
  makeRow L 99846 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨346243,0⟩ ⟨672789,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02091 {P : Nat → Prop} (L : Laws P) : AtRow P 37638 124416 :=
  makeRow L 37638 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨96574,0⟩ ⟨486165,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02092 {P : Nat → Prop} (L : Laws P) : AtRow P 79110 124416 :=
  makeRow L 79110 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨160381,0⟩ ⟨610581,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02093 {P : Nat → Prop} (L : Laws P) : AtRow P 120582 124416 :=
  makeRow L 120582 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨275014,0⟩ ⟨734997,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02094 {P : Nat → Prop} (L : Laws P) : AtRow P 774 124416 :=
  makeRow L 774 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨1679,0⟩ ⟨475333,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02095 {P : Nat → Prop} (L : Laws P) : AtRow P 62982 124416 :=
  makeRow L 62982 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨245710,0⟩ ⟨711529,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02096 {P : Nat → Prop} (L : Laws P) : AtRow P 7686 124416 :=
  makeRow L 7686 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨18470,0⟩ ⟨313133,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02097 {P : Nat → Prop} (L : Laws P) : AtRow P 49158 124416 :=
  makeRow L 49158 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨179591,0⟩ ⟨659043,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02098 {P : Nat → Prop} (L : Laws P) : AtRow P 90630 124416 :=
  makeRow L 90630 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨290347,0⟩ ⟨816507,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02099 {P : Nat → Prop} (L : Laws P) : AtRow P 28422 124416 :=
  makeRow L 28422 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨102439,0⟩ ⟨580311,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02100 {P : Nat → Prop} (L : Laws P) : AtRow P 69894 124416 :=
  makeRow L 69894 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨181783,0⟩ ⟨460589,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02101 {P : Nat → Prop} (L : Laws P) : AtRow P 111366 124416 :=
  makeRow L 111366 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨241097,0⟩ ⟨895239,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02102 {P : Nat → Prop} (L : Laws P) : AtRow P 85446 124416 :=
  makeRow L 85446 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨234119,0⟩ ⟨497453,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02103 {P : Nat → Prop} (L : Laws P) : AtRow P 23238 124416 :=
  makeRow L 23238 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨70669,0⟩ ⟨349997,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02104 {P : Nat → Prop} (L : Laws P) : AtRow P 116550 124416 :=
  makeRow L 116550 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨420058,0⟩ ⟨571181,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02105 {P : Nat → Prop} (L : Laws P) : AtRow P 47430 124416 :=
  makeRow L 47430 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.R]
    ⟨144235,0⟩ ⟨257770,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02106 {P : Nat → Prop} (L : Laws P) : AtRow P 16326 124416 :=
  makeRow L 16326 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.R]
    ⟨51014,0⟩ ⟨211114,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02107 {P : Nat → Prop} (L : Laws P) : AtRow P 78534 124416 :=
  makeRow L 78534 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.R]
    ⟨238820,0⟩ ⟨304426,186624⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02108 {P : Nat → Prop} (L : Laws P) : AtRow P 19782 124416 :=
  makeRow L 19782 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨40654,0⟩ ⟨512707,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02109 {P : Nat → Prop} (L : Laws P) : AtRow P 61254 124416 :=
  makeRow L 61254 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨141611,0⟩ ⟨660163,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02110 {P : Nat → Prop} (L : Laws P) : AtRow P 102726 124416 :=
  makeRow L 102726 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨312386,0⟩ ⟨807619,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02111 {P : Nat → Prop} (L : Laws P) : AtRow P 3366 124416 :=
  makeRow L 3366 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨10787,0⟩ ⟨302893,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02112 {P : Nat → Prop} (L : Laws P) : AtRow P 34470 124416 :=
  makeRow L 34470 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨69883,0⟩ ⟨301637,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02113 {P : Nat → Prop} (L : Laws P) : AtRow P 75942 124416 :=
  makeRow L 75942 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨273704,0⟩ ⟨380369,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02114 {P : Nat → Prop} (L : Laws P) : AtRow P 117414 124416 :=
  makeRow L 117414 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨423172,0⟩ ⟨459101,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02115 {P : Nat → Prop} (L : Laws P) : AtRow P 6822 124416 :=
  makeRow L 6822 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨16394,0⟩ ⟨249149,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02116 {P : Nat → Prop} (L : Laws P) : AtRow P 48294 124416 :=
  makeRow L 48294 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨185873,0⟩ ⟨327881,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02117 {P : Nat → Prop} (L : Laws P) : AtRow P 89766 124416 :=
  makeRow L 89766 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨242645,0⟩ ⟨406613,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02118 {P : Nat → Prop} (L : Laws P) : AtRow P 58662 124416 :=
  makeRow L 58662 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨187934,0⟩ ⟨521347,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02119 {P : Nat → Prop} (L : Laws P) : AtRow P 31014 124416 :=
  makeRow L 31014 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨111781,0⟩ ⟨368429,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02120 {P : Nat → Prop} (L : Laws P) : AtRow P 20646 124416 :=
  makeRow L 20646 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨79465,0⟩ ⟨275393,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02121 {P : Nat → Prop} (L : Laws P) : AtRow P 62118 124416 :=
  makeRow L 62118 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨239078,0⟩ ⟨354125,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02122 {P : Nat → Prop} (L : Laws P) : AtRow P 103590 124416 :=
  makeRow L 103590 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨398689,0⟩ ⟨432857,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02123 {P : Nat → Prop} (L : Laws P) : AtRow P 124326 124416 :=
  makeRow L 124326 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨398296,0⟩ ⟨589613,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02124 {P : Nat → Prop} (L : Laws P) : AtRow P 10494 124416 :=
  makeRow L 10494 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨22415,0⟩ ⟨319789,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02125 {P : Nat → Prop} (L : Laws P) : AtRow P 51966 124416 :=
  makeRow L 51966 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨166483,0⟩ ⟨627139,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02126 {P : Nat → Prop} (L : Laws P) : AtRow P 72702 124416 :=
  makeRow L 72702 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨232913,0⟩ ⟨748435,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02127 {P : Nat → Prop} (L : Laws P) : AtRow P 114174 124416 :=
  makeRow L 114174 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨274330,0⟩ ⟨848323,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02128 {P : Nat → Prop} (L : Laws P) : AtRow P 5310 124416 :=
  makeRow L 5310 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨17015,0⟩ ⟨461251,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02129 {P : Nat → Prop} (L : Laws P) : AtRow P 57150 124416 :=
  makeRow L 57150 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨115862,0⟩ ⟨430381,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02130 {P : Nat → Prop} (L : Laws P) : AtRow P 98622 124416 :=
  makeRow L 98622 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨236963,0⟩ ⟨793027,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02131 {P : Nat → Prop} (L : Laws P) : AtRow P 36414 124416 :=
  makeRow L 36414 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨93434,0⟩ ⟨571843,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02132 {P : Nat → Prop} (L : Laws P) : AtRow P 119358 124416 :=
  makeRow L 119358 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨322634,0⟩ ⟨577837,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02133 {P : Nat → Prop} (L : Laws P) : AtRow P 29502 124416 :=
  makeRow L 29502 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨81941,0⟩ ⟨547267,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02134 {P : Nat → Prop} (L : Laws P) : AtRow P 112446 124416 :=
  makeRow L 112446 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨270178,0⟩ ⟨842179,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02135 {P : Nat → Prop} (L : Laws P) : AtRow P 15102 124416 :=
  makeRow L 15102 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨48385,0⟩ ⟨418557,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02136 {P : Nat → Prop} (L : Laws P) : AtRow P 77310 124416 :=
  makeRow L 77310 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨278635,0⟩ ⟨605181,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02137 {P : Nat → Prop} (L : Laws P) : AtRow P 91134 124416 :=
  makeRow L 91134 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨291962,0⟩ ⟨574803,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02138 {P : Nat → Prop} (L : Laws P) : AtRow P 111870 124416 :=
  makeRow L 111870 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨238928,0⟩ ⟨672865,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02139 {P : Nat → Prop} (L : Laws P) : AtRow P 65214 124416 :=
  makeRow L 65214 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨235040,0⟩ ⟨360003,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02140 {P : Nat → Prop} (L : Laws P) : AtRow P 54846 124416 :=
  makeRow L 54846 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨133580,0⟩ ⟨340319,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02141 {P : Nat → Prop} (L : Laws P) : AtRow P 117054 124416 :=
  makeRow L 117054 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨355957,0⟩ ⟨458417,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02142 {P : Nat → Prop} (L : Laws P) : AtRow P 92862 124416 :=
  makeRow L 92862 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨201038,0⟩ ⟨651837,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02143 {P : Nat → Prop} (L : Laws P) : AtRow P 20286 124416 :=
  makeRow L 20286 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨65881,0⟩ ⟨257249,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02144 {P : Nat → Prop} (L : Laws P) : AtRow P 61758 124416 :=
  makeRow L 61758 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨125204,0⟩ ⟨558525,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02145 {P : Nat → Prop} (L : Laws P) : AtRow P 41022 124416 :=
  makeRow L 41022 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨85451,0⟩ ⟨628153,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02146 {P : Nat → Prop} (L : Laws P) : AtRow P 82494 124416 :=
  makeRow L 82494 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨198212,0⟩ ⟨367841,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02147 {P : Nat → Prop} (L : Laws P) : AtRow P 123966 124416 :=
  makeRow L 123966 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨402562,0⟩ ⟨745149,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02148 {P : Nat → Prop} (L : Laws P) : AtRow P 702 124416 :=
  makeRow L 702 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨1901,0⟩ ⟨375357,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02149 {P : Nat → Prop} (L : Laws P) : AtRow P 42174 124416 :=
  makeRow L 42174 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨135113,0⟩ ⟨499773,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02150 {P : Nat → Prop} (L : Laws P) : AtRow P 11070 124416 :=
  makeRow L 11070 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨42610,0⟩ ⟨406461,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02151 {P : Nat → Prop} (L : Laws P) : AtRow P 94014 124416 :=
  makeRow L 94014 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨338837,0⟩ ⟨655293,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02152 {P : Nat → Prop} (L : Laws P) : AtRow P 31806 124416 :=
  makeRow L 31806 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨103289,0⟩ ⟨468669,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02153 {P : Nat → Prop} (L : Laws P) : AtRow P 73278 124416 :=
  makeRow L 73278 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨264103,0⟩ ⟨593085,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02154 {P : Nat → Prop} (L : Laws P) : AtRow P 4158 124416 :=
  makeRow L 4158 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨14990,0⟩ ⟨457155,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02155 {P : Nat → Prop} (L : Laws P) : AtRow P 45630 124416 :=
  makeRow L 45630 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨164458,0⟩ ⟨604611,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02156 {P : Nat → Prop} (L : Laws P) : AtRow P 87102 124416 :=
  makeRow L 87102 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨282853,0⟩ ⟨752067,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02157 {P : Nat → Prop} (L : Laws P) : AtRow P 24894 124416 :=
  makeRow L 24894 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨59816,0⟩ ⟨530883,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02158 {P : Nat → Prop} (L : Laws P) : AtRow P 66366 124416 :=
  makeRow L 66366 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨191570,0⟩ ⟨678339,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02159 {P : Nat → Prop} (L : Laws P) : AtRow P 107838 124416 :=
  makeRow L 107838 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨345475,0⟩ ⟨825795,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02160 {P : Nat → Prop} (L : Laws P) : AtRow P 55998 124416 :=
  makeRow L 55998 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨121232,0⟩ ⟨342507,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02161 {P : Nat → Prop} (L : Laws P) : AtRow P 17982 124416 :=
  makeRow L 17982 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨54686,0⟩ ⟨450051,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02162 {P : Nat → Prop} (L : Laws P) : AtRow P 59454 124416 :=
  makeRow L 59454 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨128714,0⟩ ⟨349067,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02163 {P : Nat → Prop} (L : Laws P) : AtRow P 80190 124416 :=
  makeRow L 80190 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨216761,0⟩ ⟨646659,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02164 {P : Nat → Prop} (L : Laws P) : AtRow P 121662 124416 :=
  makeRow L 121662 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨416216,0⟩ ⟨467165,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02165 {P : Nat → Prop} (L : Laws P) : AtRow P 54270 124416 :=
  makeRow L 54270 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨173864,0⟩ ⟨603067,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02166 {P : Nat → Prop} (L : Laws P) : AtRow P 33534 124416 :=
  makeRow L 33534 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.I]
    ⟨107434,0⟩ ⟨499203,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02167 {P : Nat → Prop} (L : Laws P) : AtRow P 116478 124416 :=
  makeRow L 116478 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨279866,0⟩ ⟨813019,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02168 {P : Nat → Prop} (L : Laws P) : AtRow P 47358 124416 :=
  makeRow L 47358 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨101147,0⟩ ⟨515325,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02169 {P : Nat → Prop} (L : Laws P) : AtRow P 88830 124416 :=
  makeRow L 88830 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨284581,0⟩ ⟨639741,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02170 {P : Nat → Prop} (L : Laws P) : AtRow P 26622 124416 :=
  makeRow L 26622 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨63968,0⟩ ⟨453117,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02171 {P : Nat → Prop} (L : Laws P) : AtRow P 109566 124416 :=
  makeRow L 109566 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨351011,0⟩ ⟨701949,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02172 {P : Nat → Prop} (L : Laws P) : AtRow P 102654 124416 :=
  makeRow L 102654 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨219245,0⟩ ⟨646621,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02173 {P : Nat → Prop} (L : Laws P) : AtRow P 107158 124416 :=
  makeRow L 107158 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨386209,0⟩ ⟨659445,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02174 {P : Nat → Prop} (L : Laws P) : AtRow P 13846 124416 :=
  makeRow L 13846 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨47372,0⟩ ⟨524967,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02175 {P : Nat → Prop} (L : Laws P) : AtRow P 55318 124416 :=
  makeRow L 55318 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨127888,0⟩ ⟨682431,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02176 {P : Nat → Prop} (L : Laws P) : AtRow P 96790 124416 :=
  makeRow L 96790 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨363317,0⟩ ⟨839895,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02177 {P : Nat → Prop} (L : Laws P) : AtRow P 34582 124416 :=
  makeRow L 34582 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨110791,0⟩ ⟨603699,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02178 {P : Nat → Prop} (L : Laws P) : AtRow P 76054 124416 :=
  makeRow L 76054 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨274108,0⟩ ⟨761163,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02179 {P : Nat → Prop} (L : Laws P) : AtRow P 117526 124416 :=
  makeRow L 117526 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨286237,0⟩ ⟨918627,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02180 {P : Nat → Prop} (L : Laws P) : AtRow P 89878 124416 :=
  makeRow L 89878 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨287938,0⟩ ⟨482163,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02181 {P : Nat → Prop} (L : Laws P) : AtRow P 38038 124416 :=
  makeRow L 38038 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨104225,0⟩ ⟨616821,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02182 {P : Nat → Prop} (L : Laws P) : AtRow P 22486 124416 :=
  makeRow L 22486 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨51287,0⟩ ⟨418329,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02183 {P : Nat → Prop} (L : Laws P) : AtRow P 91606 124416 :=
  makeRow L 91606 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨293474,0⟩ ⟨820211,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02184 {P : Nat → Prop} (L : Laws P) : AtRow P 29398 124416 :=
  makeRow L 29398 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨62789,0⟩ ⟨584015,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02185 {P : Nat → Prop} (L : Laws P) : AtRow P 94486 124416 :=
  makeRow L 94486 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨340538,0⟩ ⟨277049,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02186 {P : Nat → Prop} (L : Laws P) : AtRow P 32278 124416 :=
  makeRow L 32278 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨69881,0⟩ ⟨198317,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02187 {P : Nat → Prop} (L : Laws P) : AtRow P 46102 124416 :=
  makeRow L 46102 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨166159,0⟩ ⟨511557,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02188 {P : Nat → Prop} (L : Laws P) : AtRow P 108310 124416 :=
  makeRow L 108310 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨346987,0⟩ ⟨698181,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02189 {P : Nat → Prop} (L : Laws P) : AtRow P 18454 124416 :=
  makeRow L 18454 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨37414,0⟩ ⟨542463,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02190 {P : Nat → Prop} (L : Laws P) : AtRow P 59926 124416 :=
  makeRow L 59926 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨164197,0⟩ ⟨699927,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02191 {P : Nat → Prop} (L : Laws P) : AtRow P 101398 124416 :=
  makeRow L 101398 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨274087,0⟩ ⟨857391,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02192 {P : Nat → Prop} (L : Laws P) : AtRow P 39190 124416 :=
  makeRow L 39190 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨94165,0⟩ ⟨621195,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02193 {P : Nat → Prop} (L : Laws P) : AtRow P 80662 124416 :=
  makeRow L 80662 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨206965,0⟩ ⟨778659,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02194 {P : Nat → Prop} (L : Laws P) : AtRow P 122134 124416 :=
  makeRow L 122134 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨313373,0⟩ ⟨936123,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02195 {P : Nat → Prop} (L : Laws P) : AtRow P 10966 124416 :=
  makeRow L 10966 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨23423,0⟩ ⟨406149,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02196 {P : Nat → Prop} (L : Laws P) : AtRow P 52438 124416 :=
  makeRow L 52438 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨167995,0⟩ ⟨530565,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02197 {P : Nat → Prop} (L : Laws P) : AtRow P 93910 124416 :=
  makeRow L 93910 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨200570,0⟩ ⟨654981,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02198 {P : Nat → Prop} (L : Laws P) : AtRow P 31702 124416 :=
  makeRow L 31702 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨97724,0⟩ ⟨468357,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02199 {P : Nat → Prop} (L : Laws P) : AtRow P 73174 124416 :=
  makeRow L 73174 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨234425,0⟩ ⟨592773,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02200 {P : Nat → Prop} (L : Laws P) : AtRow P 114646 124416 :=
  makeRow L 114646 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨275464,0⟩ ⟨717189,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02201 {P : Nat → Prop} (L : Laws P) : AtRow P 4054 124416 :=
  makeRow L 4054 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨14816,0⟩ ⟨385413,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02202 {P : Nat → Prop} (L : Laws P) : AtRow P 45526 124416 :=
  makeRow L 45526 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨92297,0⟩ ⟨509829,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02203 {P : Nat → Prop} (L : Laws P) : AtRow P 86998 124416 :=
  makeRow L 86998 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨198419,0⟩ ⟨634245,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02204 {P : Nat → Prop} (L : Laws P) : AtRow P 24790 124416 :=
  makeRow L 24790 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨75389,0⟩ ⟨447621,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02205 {P : Nat → Prop} (L : Laws P) : AtRow P 66262 124416 :=
  makeRow L 66262 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨141521,0⟩ ⟨572037,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02206 {P : Nat → Prop} (L : Laws P) : AtRow P 107734 124416 :=
  makeRow L 107734 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨345142,0⟩ ⟨696453,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02207 {P : Nat → Prop} (L : Laws P) : AtRow P 17878 124416 :=
  makeRow L 17878 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨57278,0⟩ ⟨426885,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02208 {P : Nat → Prop} (L : Laws P) : AtRow P 59350 124416 :=
  makeRow L 59350 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨144550,0⟩ ⟨551301,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02209 {P : Nat → Prop} (L : Laws P) : AtRow P 100822 124416 :=
  makeRow L 100822 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨242249,0⟩ ⟨675717,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02210 {P : Nat → Prop} (L : Laws P) : AtRow P 38614 124416 :=
  makeRow L 38614 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨82472,0⟩ ⟨489093,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02211 {P : Nat → Prop} (L : Laws P) : AtRow P 80086 124416 :=
  makeRow L 80086 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨288640,0⟩ ⟨613509,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02212 {P : Nat → Prop} (L : Laws P) : AtRow P 121558 124416 :=
  makeRow L 121558 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨259619,0⟩ ⟨737925,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02213 {P : Nat → Prop} (L : Laws P) : AtRow P 2326 124416 :=
  makeRow L 2326 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨5308,0⟩ ⟨380229,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02214 {P : Nat → Prop} (L : Laws P) : AtRow P 43798 124416 :=
  makeRow L 43798 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨128153,0⟩ ⟨504645,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02215 {P : Nat → Prop} (L : Laws P) : AtRow P 85270 124416 :=
  makeRow L 85270 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨197132,0⟩ ⟨629061,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02216 {P : Nat → Prop} (L : Laws P) : AtRow P 23062 124416 :=
  makeRow L 23062 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨88763,0⟩ ⟨442437,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02217 {P : Nat → Prop} (L : Laws P) : AtRow P 64534 124416 :=
  makeRow L 64534 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨232589,0⟩ ⟨566853,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02218 {P : Nat → Prop} (L : Laws P) : AtRow P 106006 124416 :=
  makeRow L 106006 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨397910,0⟩ ⟨691269,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02219 {P : Nat → Prop} (L : Laws P) : AtRow P 33430 124416 :=
  makeRow L 33430 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨67775,0⟩ ⟨473541,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02220 {P : Nat → Prop} (L : Laws P) : AtRow P 74902 124416 :=
  makeRow L 74902 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨269956,0⟩ ⟨597957,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02221 {P : Nat → Prop} (L : Laws P) : AtRow P 116374 124416 :=
  makeRow L 116374 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨372821,0⟩ ⟨722373,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02222 {P : Nat → Prop} (L : Laws P) : AtRow P 5782 124416 :=
  makeRow L 5782 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨18527,0⟩ ⟨390597,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02223 {P : Nat → Prop} (L : Laws P) : AtRow P 47254 124416 :=
  makeRow L 47254 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨170311,0⟩ ⟨515013,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02224 {P : Nat → Prop} (L : Laws P) : AtRow P 88726 124416 :=
  makeRow L 88726 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨288127,0⟩ ⟨639429,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02225 {P : Nat → Prop} (L : Laws P) : AtRow P 16150 124416 :=
  makeRow L 16150 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨51742,0⟩ ⟨421701,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02226 {P : Nat → Prop} (L : Laws P) : AtRow P 57622 124416 :=
  makeRow L 57622 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨197132,0⟩ ⟨546117,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02227 {P : Nat → Prop} (L : Laws P) : AtRow P 99094 124416 :=
  makeRow L 99094 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨238097,0⟩ ⟨670533,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02228 {P : Nat → Prop} (L : Laws P) : AtRow P 36886 124416 :=
  makeRow L 36886 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨119785,0⟩ ⟨483909,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02229 {P : Nat → Prop} (L : Laws P) : AtRow P 78358 124416 :=
  makeRow L 78358 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨238285,0⟩ ⟨608325,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02230 {P : Nat → Prop} (L : Laws P) : AtRow P 119830 124416 :=
  makeRow L 119830 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨273299,0⟩ ⟨732741,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02231 {P : Nat → Prop} (L : Laws P) : AtRow P 9238 124416 :=
  makeRow L 9238 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨22199,0⟩ ⟨400965,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02232 {P : Nat → Prop} (L : Laws P) : AtRow P 50710 124416 :=
  makeRow L 50710 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨115657,0⟩ ⟨525381,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02233 {P : Nat → Prop} (L : Laws P) : AtRow P 92182 124416 :=
  makeRow L 92182 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨354784,0⟩ ⟨649797,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02234 {P : Nat → Prop} (L : Laws P) : AtRow P 29974 124416 :=
  makeRow L 29974 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨91153,0⟩ ⟨463173,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02235 {P : Nat → Prop} (L : Laws P) : AtRow P 71446 124416 :=
  makeRow L 71446 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨228889,0⟩ ⟨587589,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02236 {P : Nat → Prop} (L : Laws P) : AtRow P 112918 124416 :=
  makeRow L 112918 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨271312,0⟩ ⟨712005,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02237 {P : Nat → Prop} (L : Laws P) : AtRow P 19606 124416 :=
  makeRow L 19606 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨67078,0⟩ ⟨432069,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02238 {P : Nat → Prop} (L : Laws P) : AtRow P 61078 124416 :=
  makeRow L 61078 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨195674,0⟩ ⟨556485,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02239 {P : Nat → Prop} (L : Laws P) : AtRow P 102550 124416 :=
  makeRow L 102550 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨277201,0⟩ ⟨680901,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02240 {P : Nat → Prop} (L : Laws P) : AtRow P 166 124416 :=
  makeRow L 166 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨572,0⟩ ⟨373749,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02241 {P : Nat → Prop} (L : Laws P) : AtRow P 41638 124416 :=
  makeRow L 41638 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨126622,0⟩ ⟨498165,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02242 {P : Nat → Prop} (L : Laws P) : AtRow P 83110 124416 :=
  makeRow L 83110 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨319868,0⟩ ⟨622581,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02243 {P : Nat → Prop} (L : Laws P) : AtRow P 20902 124416 :=
  makeRow L 20902 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨42377,0⟩ ⟨435957,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02244 {P : Nat → Prop} (L : Laws P) : AtRow P 62374 124416 :=
  makeRow L 62374 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨142259,0⟩ ⟨560373,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02245 {P : Nat → Prop} (L : Laws P) : AtRow P 103846 124416 :=
  makeRow L 103846 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨332686,0⟩ ⟨684789,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02246 {P : Nat → Prop} (L : Laws P) : AtRow P 13990 124416 :=
  makeRow L 13990 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨50425,0⟩ ⟨415221,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02247 {P : Nat → Prop} (L : Laws P) : AtRow P 55462 124416 :=
  makeRow L 55462 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨151966,0⟩ ⟨539637,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02248 {P : Nat → Prop} (L : Laws P) : AtRow P 96934 124416 :=
  makeRow L 96934 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨232907,0⟩ ⟨664053,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02249 {P : Nat → Prop} (L : Laws P) : AtRow P 34726 124416 :=
  makeRow L 34726 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨125159,0⟩ ⟨477429,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02250 {P : Nat → Prop} (L : Laws P) : AtRow P 76198 124416 :=
  makeRow L 76198 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨274627,0⟩ ⟨601845,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02251 {P : Nat → Prop} (L : Laws P) : AtRow P 117670 124416 :=
  makeRow L 117670 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨318071,0⟩ ⟨726261,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02252 {P : Nat → Prop} (L : Laws P) : AtRow P 7078 124416 :=
  makeRow L 7078 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨19397,0⟩ ⟨394485,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02253 {P : Nat → Prop} (L : Laws P) : AtRow P 48550 124416 :=
  makeRow L 48550 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨155539,0⟩ ⟨518901,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02254 {P : Nat → Prop} (L : Laws P) : AtRow P 90022 124416 :=
  makeRow L 90022 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨182503,0⟩ ⟨643317,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02255 {P : Nat → Prop} (L : Laws P) : AtRow P 27814 124416 :=
  makeRow L 27814 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨55747,0⟩ ⟨456693,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02256 {P : Nat → Prop} (L : Laws P) : AtRow P 69286 124416 :=
  makeRow L 69286 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨177776,0⟩ ⟨581109,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02257 {P : Nat → Prop} (L : Laws P) : AtRow P 110758 124416 :=
  makeRow L 110758 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨303473,0⟩ ⟨705525,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02258 {P : Nat → Prop} (L : Laws P) : AtRow P 1030 124416 :=
  makeRow L 1030 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨3970,0⟩ ⟨376341,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02259 {P : Nat → Prop} (L : Laws P) : AtRow P 42502 124416 :=
  makeRow L 42502 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨145406,0⟩ ⟨500757,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02260 {P : Nat → Prop} (L : Laws P) : AtRow P 83974 124416 :=
  makeRow L 83974 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨230086,0⟩ ⟨625173,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02261 {P : Nat → Prop} (L : Laws P) : AtRow P 21766 124416 :=
  makeRow L 21766 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨74467,0⟩ ⟨438549,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02262 {P : Nat → Prop} (L : Laws P) : AtRow P 63238 124416 :=
  makeRow L 63238 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨227918,0⟩ ⟨562965,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02263 {P : Nat → Prop} (L : Laws P) : AtRow P 104710 124416 :=
  makeRow L 104710 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨387754,0⟩ ⟨687381,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02264 {P : Nat → Prop} (L : Laws P) : AtRow P 14854 124416 :=
  makeRow L 14854 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨47590,0⟩ ⟨417813,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02265 {P : Nat → Prop} (L : Laws P) : AtRow P 56326 124416 :=
  makeRow L 56326 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨121942,0⟩ ⟨542229,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02266 {P : Nat → Prop} (L : Laws P) : AtRow P 97798 124416 :=
  makeRow L 97798 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨234983,0⟩ ⟨666645,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02267 {P : Nat → Prop} (L : Laws P) : AtRow P 35590 124416 :=
  makeRow L 35590 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨81173,0⟩ ⟨480021,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02268 {P : Nat → Prop} (L : Laws P) : AtRow P 77062 124416 :=
  makeRow L 77062 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨234344,0⟩ ⟨604437,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02269 {P : Nat → Prop} (L : Laws P) : AtRow P 118534 124416 :=
  makeRow L 118534 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨240305,0⟩ ⟨728853,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02270 {P : Nat → Prop} (L : Laws P) : AtRow P 7942 124416 :=
  makeRow L 7942 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨19085,0⟩ ⟨397077,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02271 {P : Nat → Prop} (L : Laws P) : AtRow P 49414 124416 :=
  makeRow L 49414 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨169052,0⟩ ⟨521493,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02272 {P : Nat → Prop} (L : Laws P) : AtRow P 90886 124416 :=
  makeRow L 90886 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨349796,0⟩ ⟨645909,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02273 {P : Nat → Prop} (L : Laws P) : AtRow P 28678 124416 :=
  makeRow L 28678 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨58141,0⟩ ⟨459285,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02274 {P : Nat → Prop} (L : Laws P) : AtRow P 70150 124416 :=
  makeRow L 70150 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨224737,0⟩ ⟨583701,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02275 {P : Nat → Prop} (L : Laws P) : AtRow P 111622 124416 :=
  makeRow L 111622 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨268198,0⟩ ⟨708117,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02276 {P : Nat → Prop} (L : Laws P) : AtRow P 44230 124416 :=
  makeRow L 44230 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨159412,0⟩ ⟨640331,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02277 {P : Nat → Prop} (L : Laws P) : AtRow P 85702 124416 :=
  makeRow L 85702 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨250759,0⟩ ⟨630357,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02278 {P : Nat → Prop} (L : Laws P) : AtRow P 23494 124416 :=
  makeRow L 23494 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨87005,0⟩ ⟨443733,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02279 {P : Nat → Prop} (L : Laws P) : AtRow P 106438 124416 :=
  makeRow L 106438 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨262769,0⟩ ⟨876527,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02280 {P : Nat → Prop} (L : Laws P) : AtRow P 13126 124416 :=
  makeRow L 13126 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨47311,0⟩ ⟨412629,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02281 {P : Nat → Prop} (L : Laws P) : AtRow P 54598 124416 :=
  makeRow L 54598 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨140090,0⟩ ⟨537045,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02282 {P : Nat → Prop} (L : Laws P) : AtRow P 96070 124416 :=
  makeRow L 96070 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨230831,0⟩ ⟨661461,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02283 {P : Nat → Prop} (L : Laws P) : AtRow P 26950 124416 :=
  makeRow L 26950 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨103727,0⟩ ⟨454101,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02284 {P : Nat → Prop} (L : Laws P) : AtRow P 68422 124416 :=
  makeRow L 68422 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨208070,0⟩ ⟨578517,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02285 {P : Nat → Prop} (L : Laws P) : AtRow P 109894 124416 :=
  makeRow L 109894 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨422951,0⟩ ⟨702933,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02286 {P : Nat → Prop} (L : Laws P) : AtRow P 99526 124416 :=
  makeRow L 99526 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨215465,0⟩ ⟨671829,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02287 {P : Nat → Prop} (L : Laws P) : AtRow P 37318 124416 :=
  makeRow L 37318 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨107722,0⟩ ⟨485205,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02288 {P : Nat → Prop} (L : Laws P) : AtRow P 40774 124416 :=
  makeRow L 40774 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨82663,0⟩ ⟨495573,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02289 {P : Nat → Prop} (L : Laws P) : AtRow P 82246 124416 :=
  makeRow L 82246 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨264040,0⟩ ⟨619989,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02290 {P : Nat → Prop} (L : Laws P) : AtRow P 123718 124416 :=
  makeRow L 123718 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨282166,0⟩ ⟨744405,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02291 {P : Nat → Prop} (L : Laws P) : AtRow P 48838 124416 :=
  makeRow L 48838 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨99011,0⟩ ⟨389823,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02292 {P : Nat → Prop} (L : Laws P) : AtRow P 111046 124416 :=
  makeRow L 111046 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨228196,0⟩ ⟨529791,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02293 {P : Nat → Prop} (L : Laws P) : AtRow P 17734 124416 :=
  makeRow L 17734 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨47939,0⟩ ⟨319839,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02294 {P : Nat → Prop} (L : Laws P) : AtRow P 95494 124416 :=
  makeRow L 95494 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨258128,0⟩ ⟨494799,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02295 {P : Nat → Prop} (L : Laws P) : AtRow P 33286 124416 :=
  makeRow L 33286 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨106639,0⟩ ⟨354831,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02296 {P : Nat → Prop} (L : Laws P) : AtRow P 4774 124416 :=
  makeRow L 4774 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨17210,0⟩ ⟨367891,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02297 {P : Nat → Prop} (L : Laws P) : AtRow P 46246 124416 :=
  makeRow L 46246 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨133493,0⟩ ⟨323993,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02298 {P : Nat → Prop} (L : Laws P) : AtRow P 87718 124416 :=
  makeRow L 87718 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨177832,0⟩ ⟨477303,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02299 {P : Nat → Prop} (L : Laws P) : AtRow P 25510 124416 :=
  makeRow L 25510 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨69899,0⟩ ⟨337335,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02300 {P : Nat → Prop} (L : Laws P) : AtRow P 56614 124416 :=
  makeRow L 56614 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨181373,0⟩ ⟨407319,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02301 {P : Nat → Prop} (L : Laws P) : AtRow P 70438 124416 :=
  makeRow L 70438 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨144749,0⟩ ⟨739839,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02302 {P : Nat → Prop} (L : Laws P) : AtRow P 111910 124416 :=
  makeRow L 111910 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨358520,0⟩ ⟨672979,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02303 {P : Nat → Prop} (L : Laws P) : AtRow P 43942 124416 :=
  makeRow L 43942 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨158374,0⟩ ⟨639237,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02304 {P : Nat → Prop} (L : Laws P) : AtRow P 106150 124416 :=
  makeRow L 106150 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨408542,0⟩ ⟨875433,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02305 {P : Nat → Prop} (L : Laws P) : AtRow P 57766 124416 :=
  makeRow L 57766 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨222328,0⟩ ⟨546549,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02306 {P : Nat → Prop} (L : Laws P) : AtRow P 119974 124416 :=
  makeRow L 119974 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨243224,0⟩ ⟨733173,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02307 {P : Nat → Prop} (L : Laws P) : AtRow P 50854 124416 :=
  makeRow L 50854 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨137464,0⟩ ⟨623185,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02308 {P : Nat → Prop} (L : Laws P) : AtRow P 113062 124416 :=
  makeRow L 113062 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨271658,0⟩ ⟨844369,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02309 {P : Nat → Prop} (L : Laws P) : AtRow P 63814 124416 :=
  makeRow L 63814 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨163736,0⟩ ⟨376461,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02310 {P : Nat → Prop} (L : Laws P) : AtRow P 11974 124416 :=
  makeRow L 11974 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨24277,0⟩ ⟨484945,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02311 {P : Nat → Prop} (L : Laws P) : AtRow P 94918 124416 :=
  makeRow L 94918 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨256571,0⟩ ⟨438669,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02312 {P : Nat → Prop} (L : Laws P) : AtRow P 32710 124416 :=
  makeRow L 32710 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨121133,0⟩ ⟨314253,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02313 {P : Nat → Prop} (L : Laws P) : AtRow P 8518 124416 :=
  makeRow L 8518 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨31123,0⟩ ⟨504737,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02314 {P : Nat → Prop} (L : Laws P) : AtRow P 49990 124416 :=
  makeRow L 49990 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨152020,0⟩ ⟨662201,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02315 {P : Nat → Prop} (L : Laws P) : AtRow P 91462 124416 :=
  makeRow L 91462 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨329639,0⟩ ⟨819665,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02316 {P : Nat → Prop} (L : Laws P) : AtRow P 18886 124416 :=
  makeRow L 18886 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨54518,0⟩ ⟨544103,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02317 {P : Nat → Prop} (L : Laws P) : AtRow P 60358 124416 :=
  makeRow L 60358 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨183548,0⟩ ⟨701567,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02318 {P : Nat → Prop} (L : Laws P) : AtRow P 101830 124416 :=
  makeRow L 101830 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨353122,0⟩ ⟨859031,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02319 {P : Nat → Prop} (L : Laws P) : AtRow P 39622 124416 :=
  makeRow L 39622 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨101665,0⟩ ⟨622835,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02320 {P : Nat → Prop} (L : Laws P) : AtRow P 81094 124416 :=
  makeRow L 81094 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨194848,0⟩ ⟨780299,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02321 {P : Nat → Prop} (L : Laws P) : AtRow P 122566 124416 :=
  makeRow L 122566 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨398015,0⟩ ⟨937763,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02322 {P : Nat → Prop} (L : Laws P) : AtRow P 3334 124416 :=
  makeRow L 3334 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨12020,0⟩ ⟨485053,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02323 {P : Nat → Prop} (L : Laws P) : AtRow P 65542 124416 :=
  makeRow L 65542 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨168170,0⟩ ⟨721249,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02324 {P : Nat → Prop} (L : Laws P) : AtRow P 58630 124416 :=
  makeRow L 58630 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨133720,0⟩ ⟨650833,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02325 {P : Nat → Prop} (L : Laws P) : AtRow P 37894 124416 :=
  makeRow L 37894 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨91051,0⟩ ⟨486933,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02326 {P : Nat → Prop} (L : Laws P) : AtRow P 120838 124416 :=
  makeRow L 120838 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨441455,0⟩ ⟨872017,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02327 {P : Nat → Prop} (L : Laws P) : AtRow P 21694 124416 :=
  makeRow L 21694 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨69503,0⟩ ⟨328749,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02328 {P : Nat → Prop} (L : Laws P) : AtRow P 63166 124416 :=
  makeRow L 63166 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨227659,0⟩ ⟨422061,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02329 {P : Nat → Prop} (L : Laws P) : AtRow P 104638 124416 :=
  makeRow L 104638 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨322543,0⟩ ⟨515373,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02330 {P : Nat → Prop} (L : Laws P) : AtRow P 11326 124416 :=
  makeRow L 11326 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨35875,0⟩ ⟨458131,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02331 {P : Nat → Prop} (L : Laws P) : AtRow P 73534 124416 :=
  makeRow L 73534 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨226667,0⟩ ⟨668083,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02332 {P : Nat → Prop} (L : Laws P) : AtRow P 49342 124416 :=
  makeRow L 49342 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨150050,0⟩ ⟨494805,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02333 {P : Nat → Prop} (L : Laws P) : AtRow P 90814 124416 :=
  makeRow L 90814 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨327304,0⟩ ⟨726403,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02334 {P : Nat → Prop} (L : Laws P) : AtRow P 59710 124416 :=
  makeRow L 59710 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨121052,0⟩ ⟨621427,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02335 {P : Nat → Prop} (L : Laws P) : AtRow P 121918 124416 :=
  makeRow L 121918 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨445400,0⟩ ⟨831379,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02336 {P : Nat → Prop} (L : Laws P) : AtRow P 13054 124416 :=
  makeRow L 13054 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨41824,0⟩ ⟨463963,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02337 {P : Nat → Prop} (L : Laws P) : AtRow P 75262 124416 :=
  makeRow L 75262 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨171653,0⟩ ⟨673915,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02338 {P : Nat → Prop} (L : Laws P) : AtRow P 6142 124416 :=
  makeRow L 6142 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨22141,0⟩ ⟨371787,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02339 {P : Nat → Prop} (L : Laws P) : AtRow P 47614 124416 :=
  makeRow L 47614 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨96530,0⟩ ⟨489885,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02340 {P : Nat → Prop} (L : Laws P) : AtRow P 89086 124416 :=
  makeRow L 89086 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨285401,0⟩ ⟨720571,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02341 {P : Nat → Prop} (L : Laws P) : AtRow P 26878 124416 :=
  makeRow L 26878 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨57407,0⟩ ⟨510619,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02342 {P : Nat → Prop} (L : Laws P) : AtRow P 68350 124416 :=
  makeRow L 68350 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨218971,0⟩ ⟨433725,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02343 {P : Nat → Prop} (L : Laws P) : AtRow P 109822 124416 :=
  makeRow L 109822 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨234554,0⟩ ⟨527037,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02344 {P : Nat → Prop} (L : Laws P) : AtRow P 10750 124416 :=
  makeRow L 10750 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨21796,0⟩ ⟨405501,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02345 {P : Nat → Prop} (L : Laws P) : AtRow P 52222 124416 :=
  makeRow L 52222 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨167303,0⟩ ⟨529917,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02346 {P : Nat → Prop} (L : Laws P) : AtRow P 93694 124416 :=
  makeRow L 93694 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨337684,0⟩ ⟨654333,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02347 {P : Nat → Prop} (L : Laws P) : AtRow P 24574 124416 :=
  makeRow L 24574 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨88571,0⟩ ⟨446973,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02348 {P : Nat → Prop} (L : Laws P) : AtRow P 66046 124416 :=
  makeRow L 66046 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨178529,0⟩ ⟨571389,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02349 {P : Nat → Prop} (L : Laws P) : AtRow P 107518 124416 :=
  makeRow L 107518 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨344450,0⟩ ⟨695805,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02350 {P : Nat → Prop} (L : Laws P) : AtRow P 38398 124416 :=
  makeRow L 38398 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨116770,0⟩ ⟨488445,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02351 {P : Nat → Prop} (L : Laws P) : AtRow P 79870 124416 :=
  makeRow L 79870 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨307400,0⟩ ⟨612861,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02352 {P : Nat → Prop} (L : Laws P) : AtRow P 121342 124416 :=
  makeRow L 121342 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨437329,0⟩ ⟨737277,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02353 {P : Nat → Prop} (L : Laws P) : AtRow P 2110 124416 :=
  makeRow L 2110 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨5417,0⟩ ⟨379581,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02354 {P : Nat → Prop} (L : Laws P) : AtRow P 43582 124416 :=
  makeRow L 43582 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨125804,0⟩ ⟨503997,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02355 {P : Nat → Prop} (L : Laws P) : AtRow P 85054 124416 :=
  makeRow L 85054 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨276202,0⟩ ⟨628413,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02356 {P : Nat → Prop} (L : Laws P) : AtRow P 22846 124416 :=
  makeRow L 22846 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨82343,0⟩ ⟨441789,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02357 {P : Nat → Prop} (L : Laws P) : AtRow P 64318 124416 :=
  makeRow L 64318 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨173858,0⟩ ⟨566205,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02358 {P : Nat → Prop} (L : Laws P) : AtRow P 105790 124416 :=
  makeRow L 105790 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨338914,0⟩ ⟨690621,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02359 {P : Nat → Prop} (L : Laws P) : AtRow P 15934 124416 :=
  makeRow L 15934 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨34970,0⟩ ⟨421053,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02360 {P : Nat → Prop} (L : Laws P) : AtRow P 57406 124416 :=
  makeRow L 57406 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨116381,0⟩ ⟨545469,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02361 {P : Nat → Prop} (L : Laws P) : AtRow P 98878 124416 :=
  makeRow L 98878 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨237578,0⟩ ⟨669885,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02362 {P : Nat → Prop} (L : Laws P) : AtRow P 36670 124416 :=
  makeRow L 36670 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨111515,0⟩ ⟨483261,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02363 {P : Nat → Prop} (L : Laws P) : AtRow P 78142 124416 :=
  makeRow L 78142 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨158419,0⟩ ⟨607677,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02364 {P : Nat → Prop} (L : Laws P) : AtRow P 119614 124416 :=
  makeRow L 119614 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨431101,0⟩ ⟨732093,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02365 {P : Nat → Prop} (L : Laws P) : AtRow P 9022 124416 :=
  makeRow L 9022 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨19535,0⟩ ⟨400317,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02366 {P : Nat → Prop} (L : Laws P) : AtRow P 50494 124416 :=
  makeRow L 50494 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨161767,0⟩ ⟨524733,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02367 {P : Nat → Prop} (L : Laws P) : AtRow P 91966 124416 :=
  makeRow L 91966 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨331456,0⟩ ⟨649149,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02368 {P : Nat → Prop} (L : Laws P) : AtRow P 29758 124416 :=
  makeRow L 29758 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨68798,0⟩ ⟨462525,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02369 {P : Nat → Prop} (L : Laws P) : AtRow P 71230 124416 :=
  makeRow L 71230 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨231311,0⟩ ⟨586941,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02370 {P : Nat → Prop} (L : Laws P) : AtRow P 112702 124416 :=
  makeRow L 112702 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨433759,0⟩ ⟨711357,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02371 {P : Nat → Prop} (L : Laws P) : AtRow P 1534 124416 :=
  makeRow L 1534 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨4150,0⟩ ⟨358665,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02372 {P : Nat → Prop} (L : Laws P) : AtRow P 43006 124416 :=
  makeRow L 43006 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨103334,0⟩ ⟨476763,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02373 {P : Nat → Prop} (L : Laws P) : AtRow P 84478 124416 :=
  makeRow L 84478 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨178370,0⟩ ⟨594861,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02374 {P : Nat → Prop} (L : Laws P) : AtRow P 22270 124416 :=
  makeRow L 22270 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨67726,0⟩ ⟨495067,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02375 {P : Nat → Prop} (L : Laws P) : AtRow P 63742 124416 :=
  makeRow L 63742 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨136139,0⟩ ⟨476277,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02376 {P : Nat → Prop} (L : Laws P) : AtRow P 105214 124416 :=
  makeRow L 105214 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨337069,0⟩ ⟨688893,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02377 {P : Nat → Prop} (L : Laws P) : AtRow P 98302 124416 :=
  makeRow L 98302 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨283754,0⟩ ⟨668157,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02378 {P : Nat → Prop} (L : Laws P) : AtRow P 119038 124416 :=
  makeRow L 119038 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨254237,0⟩ ⟨693275,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02379 {P : Nat → Prop} (L : Laws P) : AtRow P 6718 124416 :=
  makeRow L 6718 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨13622,0⟩ ⟨442579,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02380 {P : Nat → Prop} (L : Laws P) : AtRow P 68926 124416 :=
  makeRow L 68926 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨220816,0⟩ ⟨386685,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02381 {P : Nat → Prop} (L : Laws P) : AtRow P 110398 124416 :=
  makeRow L 110398 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.I,.I,.I,.D,.I,.R,.H,.I]
    ⟨397886,0⟩ ⟨742131,393216⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02382 {P : Nat → Prop} (L : Laws P) : AtRow P 17086 124416 :=
  makeRow L 17086 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨65764,0⟩ ⟨377341,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02383 {P : Nat → Prop} (L : Laws P) : AtRow P 58558 124416 :=
  makeRow L 58558 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨187601,0⟩ ⟨548925,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02384 {P : Nat → Prop} (L : Laws P) : AtRow P 100030 124416 :=
  makeRow L 100030 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨240346,0⟩ ⟨673341,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02385 {P : Nat → Prop} (L : Laws P) : AtRow P 41278 124416 :=
  makeRow L 41278 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨99182,0⟩ ⟨441853,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02386 {P : Nat → Prop} (L : Laws P) : AtRow P 82750 124416 :=
  makeRow L 82750 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨251641,0⟩ ⟨552445,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02387 {P : Nat → Prop} (L : Laws P) : AtRow P 124222 124416 :=
  makeRow L 124222 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨397963,0⟩ ⟨663037,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02388 {P : Nat → Prop} (L : Laws P) : AtRow P 190 124416 :=
  makeRow L 190 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨388,0⟩ ⟨473117,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02389 {P : Nat → Prop} (L : Laws P) : AtRow P 41662 124416 :=
  makeRow L 41662 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨150157,0⟩ ⟨630581,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02390 {P : Nat → Prop} (L : Laws P) : AtRow P 83134 124416 :=
  makeRow L 83134 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨266333,0⟩ ⟨788045,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02391 {P : Nat → Prop} (L : Laws P) : AtRow P 10558 124416 :=
  makeRow L 10558 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨40640,0⟩ ⟨512483,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02392 {P : Nat → Prop} (L : Laws P) : AtRow P 52030 124416 :=
  makeRow L 52030 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨192676,0⟩ ⟨669947,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02393 {P : Nat → Prop} (L : Laws P) : AtRow P 93502 124416 :=
  makeRow L 93502 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨299548,0⟩ ⟨827411,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02394 {P : Nat → Prop} (L : Laws P) : AtRow P 31294 124416 :=
  makeRow L 31294 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨112790,0⟩ ⟨591215,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02395 {P : Nat → Prop} (L : Laws P) : AtRow P 72766 124416 :=
  makeRow L 72766 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨153641,0⟩ ⟨748679,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02396 {P : Nat → Prop} (L : Laws P) : AtRow P 114238 124416 :=
  makeRow L 114238 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨329753,0⟩ ⟨906143,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02397 {P : Nat → Prop} (L : Laws P) : AtRow P 3646 124416 :=
  makeRow L 3646 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨7394,0⟩ ⟨486239,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02398 {P : Nat → Prop} (L : Laws P) : AtRow P 45118 124416 :=
  makeRow L 45118 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨139078,0⟩ ⟨643703,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02399 {P : Nat → Prop} (L : Laws P) : AtRow P 86590 124416 :=
  makeRow L 86590 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨197489,0⟩ ⟨801167,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02400 {P : Nat → Prop} (L : Laws P) : AtRow P 24382 124416 :=
  makeRow L 24382 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨52787,0⟩ ⟨564971,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02401 {P : Nat → Prop} (L : Laws P) : AtRow P 65854 124416 :=
  makeRow L 65854 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨158231,0⟩ ⟨722435,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02402 {P : Nat → Prop} (L : Laws P) : AtRow P 107326 124416 :=
  makeRow L 107326 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨232351,0⟩ ⟨879899,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02403 {P : Nat → Prop} (L : Laws P) : AtRow P 14014 124416 :=
  makeRow L 14014 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨50512,0⟩ ⟨525605,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02404 {P : Nat → Prop} (L : Laws P) : AtRow P 55486 124416 :=
  makeRow L 55486 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨213553,0⟩ ⟨683069,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02405 {P : Nat → Prop} (L : Laws P) : AtRow P 96958 124416 :=
  makeRow L 96958 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨279874,0⟩ ⟨840533,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02406 {P : Nat → Prop} (L : Laws P) : AtRow P 27838 124416 :=
  makeRow L 27838 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨89186,0⟩ ⟨578093,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02407 {P : Nat → Prop} (L : Laws P) : AtRow P 69310 124416 :=
  makeRow L 69310 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨177838,0⟩ ⟨735557,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02408 {P : Nat → Prop} (L : Laws P) : AtRow P 110782 124416 :=
  makeRow L 110782 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨266180,0⟩ ⟨893021,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02409 {P : Nat → Prop} (L : Laws P) : AtRow P 17470 124416 :=
  makeRow L 17470 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨53129,0⟩ ⟨538727,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02410 {P : Nat → Prop} (L : Laws P) : AtRow P 58942 124416 :=
  makeRow L 58942 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨218273,0⟩ ⟨696191,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02411 {P : Nat → Prop} (L : Laws P) : AtRow P 100414 124416 :=
  makeRow L 100414 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨257644,0⟩ ⟨853655,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02412 {P : Nat → Prop} (L : Laws P) : AtRow P 38206 124416 :=
  makeRow L 38206 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨122401,0⟩ ⟨617459,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02413 {P : Nat → Prop} (L : Laws P) : AtRow P 79678 124416 :=
  makeRow L 79678 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨191446,0⟩ ⟨774923,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02414 {P : Nat → Prop} (L : Laws P) : AtRow P 121150 124416 :=
  makeRow L 121150 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨436637,0⟩ ⟨932387,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02415 {P : Nat → Prop} (L : Laws P) : AtRow P 12286 124416 :=
  makeRow L 12286 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨24910,0⟩ ⟨389283,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02416 {P : Nat → Prop} (L : Laws P) : AtRow P 53758 124416 :=
  makeRow L 53758 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨174574,0⟩ ⟨507381,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02417 {P : Nat → Prop} (L : Laws P) : AtRow P 95230 124416 :=
  makeRow L 95230 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨305084,0⟩ ⟨625479,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02418 {P : Nat → Prop} (L : Laws P) : AtRow P 115966 124416 :=
  makeRow L 115966 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨247676,0⟩ ⟨854695,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02419 {P : Nat → Prop} (L : Laws P) : AtRow P 5374 124416 :=
  makeRow L 5374 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨11480,0⟩ ⟨461479,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02420 {P : Nat → Prop} (L : Laws P) : AtRow P 46846 124416 :=
  makeRow L 46846 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨168841,0⟩ ⟨608935,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02421 {P : Nat → Prop} (L : Laws P) : AtRow P 88318 124416 :=
  makeRow L 88318 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨188627,0⟩ ⟨756391,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02422 {P : Nat → Prop} (L : Laws P) : AtRow P 26110 124416 :=
  makeRow L 26110 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨75371,0⟩ ⟨428649,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02423 {P : Nat → Prop} (L : Laws P) : AtRow P 67582 124416 :=
  makeRow L 67582 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨162383,0⟩ ⟨546747,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02424 {P : Nat → Prop} (L : Laws P) : AtRow P 109054 124416 :=
  makeRow L 109054 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨265604,0⟩ ⟨664845,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02425 {P : Nat → Prop} (L : Laws P) : AtRow P 19198 124416 :=
  makeRow L 19198 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨61507,0⟩ ⟨510631,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02426 {P : Nat → Prop} (L : Laws P) : AtRow P 102142 124416 :=
  makeRow L 102142 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨207074,0⟩ ⟨805543,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02427 {P : Nat → Prop} (L : Laws P) : AtRow P 39934 124416 :=
  makeRow L 39934 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨127937,0⟩ ⟨468015,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02428 {P : Nat → Prop} (L : Laws P) : AtRow P 81406 124416 :=
  makeRow L 81406 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨195598,0⟩ ⟨586113,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02429 {P : Nat → Prop} (L : Laws P) : AtRow P 122878 124416 :=
  makeRow L 122878 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨442865,0⟩ ⟨704211,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02430 {P : Nat → Prop} (L : Laws P) : AtRow P 1342 124416 :=
  makeRow L 1342 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨4303,0⟩ ⟨238745,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02431 {P : Nat → Prop} (L : Laws P) : AtRow P 42814 124416 :=
  makeRow L 42814 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨154309,0⟩ ⟨317477,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02432 {P : Nat → Prop} (L : Laws P) : AtRow P 84286 124416 :=
  makeRow L 84286 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨256312,0⟩ ⟨396209,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02433 {P : Nat → Prop} (L : Laws P) : AtRow P 22078 124416 :=
  makeRow L 22078 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨84976,0⟩ ⟨278111,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02434 {P : Nat → Prop} (L : Laws P) : AtRow P 63550 124416 :=
  makeRow L 63550 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨171782,0⟩ ⟨356843,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02435 {P : Nat → Prop} (L : Laws P) : AtRow P 105022 124416 :=
  makeRow L 105022 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨283883,0⟩ ⟨435575,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02436 {P : Nat → Prop} (L : Laws P) : AtRow P 4798 124416 :=
  makeRow L 4798 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨10946,0⟩ ⟨367959,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02437 {P : Nat → Prop} (L : Laws P) : AtRow P 91198 124416 :=
  makeRow L 91198 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨333173,0⟩ ⟨766631,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02438 {P : Nat → Prop} (L : Laws P) : AtRow P 28990 124416 :=
  makeRow L 28990 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨78365,0⟩ ⟨545447,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02439 {P : Nat → Prop} (L : Laws P) : AtRow P 18622 124416 :=
  makeRow L 18622 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨54491,0⟩ ⟨407325,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02440 {P : Nat → Prop} (L : Laws P) : AtRow P 3070 124416 :=
  makeRow L 3070 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I]
    ⟨9839,0⟩ ⟨484051,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02441 {P : Nat → Prop} (L : Laws P) : AtRow P 106750 124416 :=
  makeRow L 106750 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨227993,0⟩ ⟨821927,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02442 {P : Nat → Prop} (L : Laws P) : AtRow P 37630 124416 :=
  makeRow L 37630 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨120556,0⟩ ⟨576167,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02443 {P : Nat → Prop} (L : Laws P) : AtRow P 56062 124416 :=
  makeRow L 56062 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨179605,0⟩ ⟨641703,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02444 {P : Nat → Prop} (L : Laws P) : AtRow P 118270 124416 :=
  makeRow L 118270 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨239770,0⟩ ⟨862887,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02445 {P : Nat → Prop} (L : Laws P) : AtRow P 23230 124416 :=
  makeRow L 23230 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨80561,0⟩ ⟨420447,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02446 {P : Nat → Prop} (L : Laws P) : AtRow P 95806 124416 :=
  makeRow L 95806 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨327761,0⟩ ⟨522010,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02447 {P : Nat → Prop} (L : Laws P) : AtRow P 37054 124416 :=
  makeRow L 37054 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨89033,0⟩ ⟨459813,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02448 {P : Nat → Prop} (L : Laws P) : AtRow P 9406 124416 :=
  makeRow L 9406 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨30137,0⟩ ⟨475815,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02449 {P : Nat → Prop} (L : Laws P) : AtRow P 61246 124416 :=
  makeRow L 61246 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨220739,0⟩ ⟨626613,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02450 {P : Nat → Prop} (L : Laws P) : AtRow P 102718 124416 :=
  makeRow L 102718 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨370207,0⟩ ⟨807591,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02451 {P : Nat → Prop} (L : Laws P) : AtRow P 40510 124416 :=
  makeRow L 40510 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨146005,0⟩ ⟨586407,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02452 {P : Nat → Prop} (L : Laws P) : AtRow P 123454 124416 :=
  makeRow L 123454 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨296627,0⟩ ⟨836565,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02453 {P : Nat → Prop} (L : Laws P) : AtRow P 10774 124416 :=
  makeRow L 10774 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨24575,0⟩ ⟨480679,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02454 {P : Nat → Prop} (L : Laws P) : AtRow P 52246 124416 :=
  makeRow L 52246 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨190873,0⟩ ⟨628135,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02455 {P : Nat → Prop} (L : Laws P) : AtRow P 31510 124416 :=
  makeRow L 31510 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨95824,0⟩ ⟨296017,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02456 {P : Nat → Prop} (L : Laws P) : AtRow P 72982 124416 :=
  makeRow L 72982 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨280889,0⟩ ⟨701863,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02457 {P : Nat → Prop} (L : Laws P) : AtRow P 114454 124416 :=
  makeRow L 114454 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨366670,0⟩ ⟨849319,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02458 {P : Nat → Prop} (L : Laws P) : AtRow P 86806 124416 :=
  makeRow L 86806 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨312859,0⟩ ⟨751015,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02459 {P : Nat → Prop} (L : Laws P) : AtRow P 24598 124416 :=
  makeRow L 24598 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨88657,0⟩ ⟨529831,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02460 {P : Nat → Prop} (L : Laws P) : AtRow P 66070 124416 :=
  makeRow L 66070 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨200918,0⟩ ⟨428595,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02461 {P : Nat → Prop} (L : Laws P) : AtRow P 107542 124416 :=
  makeRow L 107542 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨258395,0⟩ ⟨521907,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02462 {P : Nat → Prop} (L : Laws P) : AtRow P 17686 124416 :=
  makeRow L 17686 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨60509,0⟩ ⟨505255,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02463 {P : Nat → Prop} (L : Laws P) : AtRow P 59158 124416 :=
  makeRow L 59158 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨189523,0⟩ ⟨652711,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02464 {P : Nat → Prop} (L : Laws P) : AtRow P 100630 124416 :=
  makeRow L 100630 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨306013,0⟩ ⟨800167,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02465 {P : Nat → Prop} (L : Laws P) : AtRow P 38422 124416 :=
  makeRow L 38422 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨84317,0⟩ ⟨578983,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02466 {P : Nat → Prop} (L : Laws P) : AtRow P 79894 124416 :=
  makeRow L 79894 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨249632,0⟩ ⟨726439,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02467 {P : Nat → Prop} (L : Laws P) : AtRow P 121366 124416 :=
  makeRow L 121366 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨473477,0⟩ ⟨873895,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02468 {P : Nat → Prop} (L : Laws P) : AtRow P 12502 124416 :=
  makeRow L 12502 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨30452,0⟩ ⟨486823,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02469 {P : Nat → Prop} (L : Laws P) : AtRow P 53974 124416 :=
  makeRow L 53974 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨115277,0⟩ ⟨634279,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02470 {P : Nat → Prop} (L : Laws P) : AtRow P 95446 124416 :=
  makeRow L 95446 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨305776,0⟩ ⟨781735,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02471 {P : Nat → Prop} (L : Laws P) : AtRow P 33238 124416 :=
  makeRow L 33238 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨82060,0⟩ ⟨560551,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02472 {P : Nat → Prop} (L : Laws P) : AtRow P 74710 124416 :=
  makeRow L 74710 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨205133,0⟩ ⟨708007,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02473 {P : Nat → Prop} (L : Laws P) : AtRow P 116182 124416 :=
  makeRow L 116182 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨372206,0⟩ ⟨855463,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02474 {P : Nat → Prop} (L : Laws P) : AtRow P 5590 124416 :=
  makeRow L 5590 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨17912,0⟩ ⟨462247,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02475 {P : Nat → Prop} (L : Laws P) : AtRow P 88534 124416 :=
  makeRow L 88534 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨319087,0⟩ ⟨757159,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02476 {P : Nat → Prop} (L : Laws P) : AtRow P 26326 124416 :=
  makeRow L 26326 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨56228,0⟩ ⟨535975,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02477 {P : Nat → Prop} (L : Laws P) : AtRow P 67798 124416 :=
  makeRow L 67798 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨162902,0⟩ ⟨683431,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02478 {P : Nat → Prop} (L : Laws P) : AtRow P 109270 124416 :=
  makeRow L 109270 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨233375,0⟩ ⟨830887,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02479 {P : Nat → Prop} (L : Laws P) : AtRow P 1558 124416 :=
  makeRow L 1558 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨3161,0⟩ ⟨239155,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02480 {P : Nat → Prop} (L : Laws P) : AtRow P 43030 124416 :=
  makeRow L 43030 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨149221,0⟩ ⟨317887,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02481 {P : Nat → Prop} (L : Laws P) : AtRow P 84502 124416 :=
  makeRow L 84502 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨325226,0⟩ ⟨396619,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02482 {P : Nat → Prop} (L : Laws P) : AtRow P 22294 124416 :=
  makeRow L 22294 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨71425,0⟩ ⟨278521,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02483 {P : Nat → Prop} (L : Laws P) : AtRow P 63766 124416 :=
  makeRow L 63766 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨153214,0⟩ ⟨357253,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02484 {P : Nat → Prop} (L : Laws P) : AtRow P 105238 124416 :=
  makeRow L 105238 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨379289,0⟩ ⟨435985,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02485 {P : Nat → Prop} (L : Laws P) : AtRow P 53398 124416 :=
  makeRow L 53398 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨197743,0⟩ ⟨600125,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02486 {P : Nat → Prop} (L : Laws P) : AtRow P 25750 124416 :=
  makeRow L 25750 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨92809,0⟩ ⟨190055,157464⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02487 {P : Nat → Prop} (L : Laws P) : AtRow P 67222 124416 :=
  makeRow L 67222 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨215357,0⟩ ⟨545721,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02488 {P : Nat → Prop} (L : Laws P) : AtRow P 108694 124416 :=
  makeRow L 108694 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨261163,0⟩ ⟨828839,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02489 {P : Nat → Prop} (L : Laws P) : AtRow P 15382 124416 :=
  makeRow L 15382 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨55442,0⟩ ⟨497063,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02490 {P : Nat → Prop} (L : Laws P) : AtRow P 77590 124416 :=
  makeRow L 77590 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨248572,0⟩ ⟨718247,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02491 {P : Nat → Prop} (L : Laws P) : AtRow P 70678 124416 :=
  makeRow L 70678 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨214931,0⟩ ⟨329223,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02492 {P : Nat → Prop} (L : Laws P) : AtRow P 3286 124416 :=
  makeRow L 3286 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨10531,0⟩ ⟨484871,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02493 {P : Nat → Prop} (L : Laws P) : AtRow P 44758 124416 :=
  makeRow L 44758 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨95594,0⟩ ⟨642335,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02494 {P : Nat → Prop} (L : Laws P) : AtRow P 86230 124416 :=
  makeRow L 86230 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨212882,0⟩ ⟨799799,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02495 {P : Nat → Prop} (L : Laws P) : AtRow P 24022 124416 :=
  makeRow L 24022 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨76961,0⟩ ⟨263891,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02496 {P : Nat → Prop} (L : Laws P) : AtRow P 17110 124416 :=
  makeRow L 17110 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨36545,0⟩ ⟨537359,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02497 {P : Nat → Prop} (L : Laws P) : AtRow P 58582 124416 :=
  makeRow L 58582 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨187678,0⟩ ⟨694823,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02498 {P : Nat → Prop} (L : Laws P) : AtRow P 100054 124416 :=
  makeRow L 100054 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨213692,0⟩ ⟨852287,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02499 {P : Nat → Prop} (L : Laws P) : AtRow P 37846 124416 :=
  makeRow L 37846 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨140152,0⟩ ⟨616091,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02500 {P : Nat → Prop} (L : Laws P) : AtRow P 120790 124416 :=
  makeRow L 120790 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨367318,0⟩ ⟨581231,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02501 {P : Nat → Prop} (L : Laws P) : AtRow P 10198 124416 :=
  makeRow L 10198 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H]
    ⟨39254,0⟩ ⟨511117,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02502 {P : Nat → Prop} (L : Laws P) : AtRow P 51670 124416 :=
  makeRow L 51670 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨124151,0⟩ ⟨668579,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02503 {P : Nat → Prop} (L : Laws P) : AtRow P 93142 124416 :=
  makeRow L 93142 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨226850,0⟩ ⟨773543,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02504 {P : Nat → Prop} (L : Laws P) : AtRow P 30934 124416 :=
  makeRow L 30934 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨111493,0⟩ ⟨552359,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02505 {P : Nat → Prop} (L : Laws P) : AtRow P 72406 124416 :=
  makeRow L 72406 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨154643,0⟩ ⟨747311,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02506 {P : Nat → Prop} (L : Laws P) : AtRow P 113878 124416 :=
  makeRow L 113878 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨364825,0⟩ ⟨904775,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02507 {P : Nat → Prop} (L : Laws P) : AtRow P 62470 124416 :=
  makeRow L 62470 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨150100,0⟩ ⟨315371,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02508 {P : Nat → Prop} (L : Laws P) : AtRow P 97030 124416 :=
  makeRow L 97030 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨262280,0⟩ ⟨787367,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02509 {P : Nat → Prop} (L : Laws P) : AtRow P 34822 124416 :=
  makeRow L 34822 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨114626,0⟩ ⟨566183,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02510 {P : Nat → Prop} (L : Laws P) : AtRow P 117766 124416 :=
  makeRow L 117766 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨238748,0⟩ ⟨689653,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02511 {P : Nat → Prop} (L : Laws P) : AtRow P 48646 124416 :=
  makeRow L 48646 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨116885,0⟩ ⟨461501,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02512 {P : Nat → Prop} (L : Laws P) : AtRow P 90118 124416 :=
  makeRow L 90118 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨205535,0⟩ ⟨381395,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02513 {P : Nat → Prop} (L : Laws P) : AtRow P 27910 124416 :=
  makeRow L 27910 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨56584,0⟩ ⟨270803,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02514 {P : Nat → Prop} (L : Laws P) : AtRow P 110854 124416 :=
  makeRow L 110854 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨426646,0⟩ ⟨627389,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02515 {P : Nat → Prop} (L : Laws P) : AtRow P 1990 124416 :=
  makeRow L 1990 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨4984,0⟩ ⟨337085,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02516 {P : Nat → Prop} (L : Laws P) : AtRow P 43462 124416 :=
  makeRow L 43462 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨111517,0⟩ ⟨298451,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02517 {P : Nat → Prop} (L : Laws P) : AtRow P 64198 124416 :=
  makeRow L 64198 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨247082,0⟩ ⟨502973,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02518 {P : Nat → Prop} (L : Laws P) : AtRow P 105670 124416 :=
  makeRow L 105670 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨253897,0⟩ ⟨409043,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02519 {P : Nat → Prop} (L : Laws P) : AtRow P 33094 124416 :=
  makeRow L 33094 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨96833,0⟩ ⟨420029,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02520 {P : Nat → Prop} (L : Laws P) : AtRow P 74566 124416 :=
  makeRow L 74566 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨151169,0⟩ ⟨353747,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02521 {P : Nat → Prop} (L : Laws P) : AtRow P 15814 124416 :=
  makeRow L 15814 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨42749,0⟩ ⟨236639,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02522 {P : Nat → Prop} (L : Laws P) : AtRow P 78022 124416 :=
  makeRow L 78022 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨237263,0⟩ ⟨341615,209952⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02523 {P : Nat → Prop} (L : Laws P) : AtRow P 8902 124416 :=
  makeRow L 8902 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨28912,0⟩ ⟨253097,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02524 {P : Nat → Prop} (L : Laws P) : AtRow P 50374 124416 :=
  makeRow L 50374 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨102125,0⟩ ⟨621479,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02525 {P : Nat → Prop} (L : Laws P) : AtRow P 71110 124416 :=
  makeRow L 71110 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨249959,0⟩ ⟨371195,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02526 {P : Nat → Prop} (L : Laws P) : AtRow P 112582 124416 :=
  makeRow L 112582 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨433297,0⟩ ⟨842663,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02527 {P : Nat → Prop} (L : Laws P) : AtRow P 19270 124416 :=
  makeRow L 19270 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨52802,0⟩ ⟨510887,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02528 {P : Nat → Prop} (L : Laws P) : AtRow P 60742 124416 :=
  makeRow L 60742 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨210641,0⟩ ⟨527269,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02529 {P : Nat → Prop} (L : Laws P) : AtRow P 102214 124416 :=
  makeRow L 102214 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨368390,0⟩ ⟨645367,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02530 {P : Nat → Prop} (L : Laws P) : AtRow P 2854 124416 :=
  makeRow L 2854 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨6512,0⟩ ⟨483231,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02531 {P : Nat → Prop} (L : Laws P) : AtRow P 96166 124416 :=
  makeRow L 96166 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨292438,0⟩ ⟨837525,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02532 {P : Nat → Prop} (L : Laws P) : AtRow P 33958 124416 :=
  makeRow L 33958 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨124061,0⟩ ⟨601329,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02533 {P : Nat → Prop} (L : Laws P) : AtRow P 89254 124416 :=
  makeRow L 89254 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨241261,0⟩ ⟨759719,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02534 {P : Nat → Prop} (L : Laws P) : AtRow P 27046 124416 :=
  makeRow L 27046 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨97480,0⟩ ⟨538535,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02535 {P : Nat → Prop} (L : Laws P) : AtRow P 16678 124416 :=
  makeRow L 16678 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨60113,0⟩ ⟨401789,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02536 {P : Nat → Prop} (L : Laws P) : AtRow P 58150 124416 :=
  makeRow L 58150 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨176834,0⟩ ⟨649127,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02537 {P : Nat → Prop} (L : Laws P) : AtRow P 71974 124416 :=
  makeRow L 71974 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨218872,0⟩ ⟨523709,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02538 {P : Nat → Prop} (L : Laws P) : AtRow P 113446 124416 :=
  makeRow L 113446 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨408871,0⟩ ⟨422867,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02539 {P : Nat → Prop} (L : Laws P) : AtRow P 20134 124416 :=
  makeRow L 20134 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨65386,0⟩ ⟨256979,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02540 {P : Nat → Prop} (L : Laws P) : AtRow P 103078 124416 :=
  makeRow L 103078 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨371504,0⟩ ⟨606653,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02541 {P : Nat → Prop} (L : Laws P) : AtRow P 40870 124416 :=
  makeRow L 40870 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨110477,0⟩ ⟨440765,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02542 {P : Nat → Prop} (L : Laws P) : AtRow P 82342 124416 :=
  makeRow L 82342 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨316913,0⟩ ⟨367571,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02543 {P : Nat → Prop} (L : Laws P) : AtRow P 62758 124416 :=
  makeRow L 62758 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨201056,0⟩ ⟨443674,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02544 {P : Nat → Prop} (L : Laws P) : AtRow P 93862 124416 :=
  makeRow L 93862 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨240833,0⟩ ⟨517402,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02545 {P : Nat → Prop} (L : Laws P) : AtRow P 31654 124416 :=
  makeRow L 31654 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨81221,0⟩ ⟨369946,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02546 {P : Nat → Prop} (L : Laws P) : AtRow P 4006 124416 :=
  makeRow L 4006 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨9628,0⟩ ⟨342461,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02547 {P : Nat → Prop} (L : Laws P) : AtRow P 86950 124416 :=
  makeRow L 86950 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨176275,0⟩ ⟨563645,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02548 {P : Nat → Prop} (L : Laws P) : AtRow P 24742 124416 :=
  makeRow L 24742 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨65230,0⟩ ⟨397757,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02549 {P : Nat → Prop} (L : Laws P) : AtRow P 66214 124416 :=
  makeRow L 66214 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨136069,0⟩ ⟨508349,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02550 {P : Nat → Prop} (L : Laws P) : AtRow P 35110 124416 :=
  makeRow L 35110 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨84362,0⟩ ⟨425405,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02551 {P : Nat → Prop} (L : Laws P) : AtRow P 118054 124416 :=
  makeRow L 118054 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨378203,0⟩ ⟨646589,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02552 {P : Nat → Prop} (L : Laws P) : AtRow P 7462 124416 :=
  makeRow L 7462 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨23909,0⟩ ⟨395637,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02553 {P : Nat → Prop} (L : Laws P) : AtRow P 48934 124416 :=
  makeRow L 48934 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨117577,0⟩ ⟨520053,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02554 {P : Nat → Prop} (L : Laws P) : AtRow P 90406 124416 :=
  makeRow L 90406 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨206192,0⟩ ⟨644469,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02555 {P : Nat → Prop} (L : Laws P) : AtRow P 17830 124416 :=
  makeRow L 17830 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨57124,0⟩ ⟨426741,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02556 {P : Nat → Prop} (L : Laws P) : AtRow P 59302 124416 :=
  makeRow L 59302 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨135253,0⟩ ⟨551157,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02557 {P : Nat → Prop} (L : Laws P) : AtRow P 100774 124416 :=
  makeRow L 100774 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨306451,0⟩ ⟨675573,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02558 {P : Nat → Prop} (L : Laws P) : AtRow P 38566 124416 :=
  makeRow L 38566 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨104249,0⟩ ⟨488949,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02559 {P : Nat → Prop} (L : Laws P) : AtRow P 80038 124416 :=
  makeRow L 80038 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨273818,0⟩ ⟨613365,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02560 {P : Nat → Prop} (L : Laws P) : AtRow P 121510 124416 :=
  makeRow L 121510 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨291956,0⟩ ⟨737781,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02561 {P : Nat → Prop} (L : Laws P) : AtRow P 11782 124416 :=
  makeRow L 11782 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨45970,0⟩ ⟨363197,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02562 {P : Nat → Prop} (L : Laws P) : AtRow P 94726 124416 :=
  makeRow L 94726 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨303469,0⟩ ⟨584381,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02563 {P : Nat → Prop} (L : Laws P) : AtRow P 32518 124416 :=
  makeRow L 32518 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨78134,0⟩ ⟨418493,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02564 {P : Nat → Prop} (L : Laws P) : AtRow P 73990 124416 :=
  makeRow L 73990 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨225002,0⟩ ⟨529085,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02565 {P : Nat → Prop} (L : Laws P) : AtRow P 4870 124416 :=
  makeRow L 4870 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨11864,0⟩ ⟨387861,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02566 {P : Nat → Prop} (L : Laws P) : AtRow P 46342 124416 :=
  makeRow L 46342 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨135596,0⟩ ⟨512277,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02567 {P : Nat → Prop} (L : Laws P) : AtRow P 87814 124416 :=
  makeRow L 87814 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨267040,0⟩ ⟨636693,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02568 {P : Nat → Prop} (L : Laws P) : AtRow P 25606 124416 :=
  makeRow L 25606 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨92290,0⟩ ⟨450069,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02569 {P : Nat → Prop} (L : Laws P) : AtRow P 67078 124416 :=
  makeRow L 67078 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨258167,0⟩ ⟨574485,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02570 {P : Nat → Prop} (L : Laws P) : AtRow P 108550 124416 :=
  makeRow L 108550 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨371359,0⟩ ⟨698901,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02571 {P : Nat → Prop} (L : Laws P) : AtRow P 101638 124416 :=
  makeRow L 101638 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨366314,0⟩ ⟨535834,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02572 {P : Nat → Prop} (L : Laws P) : AtRow P 39430 124416 :=
  makeRow L 39430 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨126322,0⟩ ⟨388378,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02573 {P : Nat → Prop} (L : Laws P) : AtRow P 23878 124416 :=
  makeRow L 23878 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨82807,0⟩ ⟨351514,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02574 {P : Nat → Prop} (L : Laws P) : AtRow P 65350 124416 :=
  makeRow L 65350 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨251516,0⟩ ⟨506045,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02575 {P : Nat → Prop} (L : Laws P) : AtRow P 54982 124416 :=
  makeRow L 54982 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨171794,0⟩ ⟨425242,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02576 {P : Nat → Prop} (L : Laws P) : AtRow P 96454 124416 :=
  makeRow L 96454 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨260723,0⟩ ⟨838619,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02577 {P : Nat → Prop} (L : Laws P) : AtRow P 34246 124416 :=
  makeRow L 34246 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨117161,0⟩ ⟨602423,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02578 {P : Nat → Prop} (L : Laws P) : AtRow P 117190 124416 :=
  makeRow L 117190 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R]
    ⟨285418,0⟩ ⟨572698,294912⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02579 {P : Nat → Prop} (L : Laws P) : AtRow P 6598 124416 :=
  makeRow L 6598 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨13561,0⟩ ⟨349373,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02580 {P : Nat → Prop} (L : Laws P) : AtRow P 48070 124416 :=
  makeRow L 48070 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨117077,0⟩ ⟨459965,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02581 {P : Nat → Prop} (L : Laws P) : AtRow P 89542 124416 :=
  makeRow L 89542 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨344623,0⟩ ⟨570557,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02582 {P : Nat → Prop} (L : Laws P) : AtRow P 27334 124416 :=
  makeRow L 27334 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨78904,0⟩ ⟨404669,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02583 {P : Nat → Prop} (L : Laws P) : AtRow P 68806 124416 :=
  makeRow L 68806 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨139492,0⟩ ⟨515261,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02584 {P : Nat → Prop} (L : Laws P) : AtRow P 110278 124416 :=
  makeRow L 110278 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨424429,0⟩ ⟨625853,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02585 {P : Nat → Prop} (L : Laws P) : AtRow P 79174 124416 :=
  makeRow L 79174 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨257108,0⟩ ⟨542909,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02586 {P : Nat → Prop} (L : Laws P) : AtRow P 120646 124416 :=
  makeRow L 120646 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨289880,0⟩ ⟨653501,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02587 {P : Nat → Prop} (L : Laws P) : AtRow P 10054 124416 :=
  makeRow L 10054 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨27928,0⟩ ⟨403413,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02588 {P : Nat → Prop} (L : Laws P) : AtRow P 51526 124416 :=
  makeRow L 51526 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨117518,0⟩ ⟨527829,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02589 {P : Nat → Prop} (L : Laws P) : AtRow P 92998 124416 :=
  makeRow L 92998 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨275819,0⟩ ⟨652245,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02590 {P : Nat → Prop} (L : Laws P) : AtRow P 87238 124416 :=
  makeRow L 87238 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨335756,0⟩ ⟨803627,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l02591 {P : Nat → Prop} (L : Laws P) : AtRow P 25030 124416 :=
  makeRow L 25030 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨97652,0⟩ ⟨567431,472392⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
