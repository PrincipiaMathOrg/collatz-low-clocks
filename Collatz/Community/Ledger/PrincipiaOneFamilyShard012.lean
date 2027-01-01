import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l01152 {P : Nat → Prop} (L : Laws P) : AtRow P 34951 41472 :=
  makeRow L 34951 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨111973,0⟩ ⟨217629,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01153 {P : Nat → Prop} (L : Laws P) : AtRow P 23719 41472 :=
  makeRow L 23719 41472
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨91292,0⟩ ⟨173845,110592⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01154 {P : Nat → Prop} (L : Laws P) : AtRow P 37543 41472 :=
  makeRow L 37543 41472
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨144496,0⟩ ⟨210709,110592⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01155 {P : Nat → Prop} (L : Laws P) : AtRow P 9895 41472 :=
  makeRow L 9895 41472
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨31703,0⟩ ⟨136981,110592⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01156 {P : Nat → Prop} (L : Laws P) : AtRow P 30631 41472 :=
  makeRow L 30631 41472
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨71782,0⟩ ⟨243351,139968⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01157 {P : Nat → Prop} (L : Laws P) : AtRow P 22279 41472 :=
  makeRow L 22279 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨80299,0⟩ ⟨181543,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01158 {P : Nat → Prop} (L : Laws P) : AtRow P 11911 41472 :=
  makeRow L 11911 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨25441,0⟩ ⟨152019,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01159 {P : Nat → Prop} (L : Laws P) : AtRow P 25735 41472 :=
  makeRow L 25735 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨92755,0⟩ ⟨191385,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01160 {P : Nat → Prop} (L : Laws P) : AtRow P 36103 41472 :=
  makeRow L 36103 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨109790,0⟩ ⟨220909,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01161 {P : Nat → Prop} (L : Laws P) : AtRow P 8455 41472 :=
  makeRow L 8455 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨32545,0⟩ ⟨142177,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01162 {P : Nat → Prop} (L : Laws P) : AtRow P 39559 41472 :=
  makeRow L 39559 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨84490,0⟩ ⟨230751,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01163 {P : Nat → Prop} (L : Laws P) : AtRow P 22663 41472 :=
  makeRow L 22663 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨72607,0⟩ ⟨182637,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01164 {P : Nat → Prop} (L : Laws P) : AtRow P 36487 41472 :=
  makeRow L 36487 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨77929,0⟩ ⟨222003,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01165 {P : Nat → Prop} (L : Laws P) : AtRow P 8839 41472 :=
  makeRow L 8839 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨18880,0⟩ ⟨143271,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01166 {P : Nat → Prop} (L : Laws P) : AtRow P 13447 41472 :=
  makeRow L 13447 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨32312,0⟩ ⟨156393,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01167 {P : Nat → Prop} (L : Laws P) : AtRow P 6535 41472 :=
  makeRow L 6535 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨20939,0⟩ ⟨170695,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01168 {P : Nat → Prop} (L : Laws P) : AtRow P 27271 41472 :=
  makeRow L 27271 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨58246,0⟩ ⟨195759,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01169 {P : Nat → Prop} (L : Laws P) : AtRow P 41095 41472 :=
  makeRow L 41095 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨131656,0⟩ ⟨235125,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01170 {P : Nat → Prop} (L : Laws P) : AtRow P 31879 41472 :=
  makeRow L 31879 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨109064,0⟩ ⟨208881,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01171 {P : Nat → Prop} (L : Laws P) : AtRow P 4231 41472 :=
  makeRow L 4231 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨13558,0⟩ ⟨130149,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01172 {P : Nat → Prop} (L : Laws P) : AtRow P 18055 41472 :=
  makeRow L 18055 41472
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨38563,0⟩ ⟨169515,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01173 {P : Nat → Prop} (L : Laws P) : AtRow P 20863 41472 :=
  makeRow L 20863 41472
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I]
    ⟨47585,0⟩ ⟨187007,124416⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01174 {P : Nat → Prop} (L : Laws P) : AtRow P 34687 41472 :=
  makeRow L 34687 41472
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I]
    ⟨98987,0⟩ ⟨228479,124416⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01175 {P : Nat → Prop} (L : Laws P) : AtRow P 7039 41472 :=
  makeRow L 7039 41472
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I]
    ⟨24085,0⟩ ⟨145535,124416⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01176 {P : Nat → Prop} (L : Laws P) : AtRow P 11647 41472 :=
  makeRow L 11647 41472
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I]
    ⟨23614,0⟩ ⟨159359,124416⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01177 {P : Nat → Prop} (L : Laws P) : AtRow P 25471 41472 :=
  makeRow L 25471 41472
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I]
    ⟨65356,0⟩ ⟨200831,124416⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01178 {P : Nat → Prop} (L : Laws P) : AtRow P 39295 41472 :=
  makeRow L 39295 41472
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I]
    ⟨134434,0⟩ ⟨242303,124416⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01179 {P : Nat → Prop} (L : Laws P) : AtRow P 2431 41472 :=
  makeRow L 2431 41472
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I]
    ⟨7898,0⟩ ⟨131711,124416⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01180 {P : Nat → Prop} (L : Laws P) : AtRow P 30079 41472 :=
  makeRow L 30079 41472
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I]
    ⟨81308,0⟩ ⟨214655,124416⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01181 {P : Nat → Prop} (L : Laws P) : AtRow P 35695 41472 :=
  makeRow L 35695 41472
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨81412,0⟩ ⟨219747,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01182 {P : Nat → Prop} (L : Laws P) : AtRow P 12187 41472 :=
  makeRow L 12187 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨39046,0⟩ ⟨152805,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01183 {P : Nat → Prop} (L : Laws P) : AtRow P 32923 41472 :=
  makeRow L 32923 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨105476,0⟩ ⟨264519,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01184 {P : Nat → Prop} (L : Laws P) : AtRow P 26011 41472 :=
  makeRow L 26011 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨55555,0⟩ ⟨192171,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01185 {P : Nat → Prop} (L : Laws P) : AtRow P 39835 41472 :=
  makeRow L 39835 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨129362,0⟩ ⟨231537,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01186 {P : Nat → Prop} (L : Laws P) : AtRow P 16795 41472 :=
  makeRow L 16795 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨35872,0⟩ ⟨165927,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01187 {P : Nat → Prop} (L : Laws P) : AtRow P 30619 41472 :=
  makeRow L 30619 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨98095,0⟩ ⟨205293,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01188 {P : Nat → Prop} (L : Laws P) : AtRow P 21403 41472 :=
  makeRow L 21403 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨51428,0⟩ ⟨179049,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01189 {P : Nat → Prop} (L : Laws P) : AtRow P 35227 41472 :=
  makeRow L 35227 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨75238,0⟩ ⟨218415,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01190 {P : Nat → Prop} (L : Laws P) : AtRow P 7579 41472 :=
  makeRow L 7579 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨16189,0⟩ ⟨139683,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01191 {P : Nat → Prop} (L : Laws P) : AtRow P 2827 41472 :=
  makeRow L 2827 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨6040,0⟩ ⟨126151,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01192 {P : Nat → Prop} (L : Laws P) : AtRow P 16651 41472 :=
  makeRow L 16651 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨53347,0⟩ ⟨165517,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01193 {P : Nat → Prop} (L : Laws P) : AtRow P 30475 41472 :=
  makeRow L 30475 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨65089,0⟩ ⟨204883,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01194 {P : Nat → Prop} (L : Laws P) : AtRow P 35083 41472 :=
  makeRow L 35083 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨112396,0⟩ ⟨218005,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01195 {P : Nat → Prop} (L : Laws P) : AtRow P 7435 41472 :=
  makeRow L 7435 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨17867,0⟩ ⟨139273,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01196 {P : Nat → Prop} (L : Laws P) : AtRow P 12043 41472 :=
  makeRow L 12043 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨25723,0⟩ ⟨152395,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01197 {P : Nat → Prop} (L : Laws P) : AtRow P 25867 41472 :=
  makeRow L 25867 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨99559,0⟩ ⟨191761,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01198 {P : Nat → Prop} (L : Laws P) : AtRow P 39691 41472 :=
  makeRow L 39691 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨84772,0⟩ ⟨231127,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01199 {P : Nat → Prop} (L : Laws P) : AtRow P 10507 41472 :=
  makeRow L 10507 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨33664,0⟩ ⟨148021,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01200 {P : Nat → Prop} (L : Laws P) : AtRow P 24331 41472 :=
  makeRow L 24331 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨51967,0⟩ ⟨187387,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01201 {P : Nat → Prop} (L : Laws P) : AtRow P 38155 41472 :=
  makeRow L 38155 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨88211,0⟩ ⟨226753,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01202 {P : Nat → Prop} (L : Laws P) : AtRow P 1291 41472 :=
  makeRow L 1291 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨3493,0⟩ ⟨121777,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01203 {P : Nat → Prop} (L : Laws P) : AtRow P 15115 41472 :=
  makeRow L 15115 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨32284,0⟩ ⟨161143,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01204 {P : Nat → Prop} (L : Laws P) : AtRow P 33547 41472 :=
  makeRow L 33547 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨71650,0⟩ ⟨213631,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01205 {P : Nat → Prop} (L : Laws P) : AtRow P 5899 41472 :=
  makeRow L 5899 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨12601,0⟩ ⟨134899,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01206 {P : Nat → Prop} (L : Laws P) : AtRow P 19723 41472 :=
  makeRow L 19723 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨67478,0⟩ ⟨174265,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01207 {P : Nat → Prop} (L : Laws P) : AtRow P 40459 41472 :=
  makeRow L 40459 41472
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨97214,0⟩ ⟨233313,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01208 {P : Nat → Prop} (L : Laws P) : AtRow P 8059 41472 :=
  makeRow L 8059 41472
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨19366,0⟩ ⟨141049,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01209 {P : Nat → Prop} (L : Laws P) : AtRow P 16699 41472 :=
  makeRow L 16699 41472
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨46382,0⟩ ⟨165653,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01210 {P : Nat → Prop} (L : Laws P) : AtRow P 30523 41472 :=
  makeRow L 30523 41472
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨82508,0⟩ ⟨205019,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01211 {P : Nat → Prop} (L : Laws P) : AtRow P 21307 41472 :=
  makeRow L 21307 41472
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨72896,0⟩ ⟨178775,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01212 {P : Nat → Prop} (L : Laws P) : AtRow P 35131 41472 :=
  makeRow L 35131 41472
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨114086,0⟩ ⟨218141,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01213 {P : Nat → Prop} (L : Laws P) : AtRow P 7483 41472 :=
  makeRow L 7483 41472
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨20786,0⟩ ⟨139409,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01214 {P : Nat → Prop} (L : Laws P) : AtRow P 1435 41472 :=
  makeRow L 1435 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨3067,0⟩ ⟨122187,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01215 {P : Nat → Prop} (L : Laws P) : AtRow P 15259 41472 :=
  makeRow L 15259 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨58732,0⟩ ⟨161553,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01216 {P : Nat → Prop} (L : Laws P) : AtRow P 29083 41472 :=
  makeRow L 29083 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨62116,0⟩ ⟨200919,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01217 {P : Nat → Prop} (L : Laws P) : AtRow P 33691 41472 :=
  makeRow L 33691 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨121429,0⟩ ⟨214041,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01218 {P : Nat → Prop} (L : Laws P) : AtRow P 6043 41472 :=
  makeRow L 6043 41472
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨19363,0⟩ ⟨135309,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01219 {P : Nat → Prop} (L : Laws P) : AtRow P 25915 41472 :=
  makeRow L 25915 41472
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨78809,0⟩ ⟨191897,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01220 {P : Nat → Prop} (L : Laws P) : AtRow P 39739 41472 :=
  makeRow L 39739 41472
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨145180,0⟩ ⟨231263,118098⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01221 {P : Nat → Prop} (L : Laws P) : AtRow P 32406 124416 :=
  makeRow L 32406 124416
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.D,.I,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.O,.H,.H,.I]
    ⟨103820,0⟩ ⟨396957,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01222 {P : Nat → Prop} (L : Laws P) : AtRow P 48318 124416 :=
  makeRow L 48318 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.O,.H,.H,.I]
    ⟨154796,0⟩ ⟨460627,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01223 {P : Nat → Prop} (L : Laws P) : AtRow P 52734 124416 :=
  makeRow L 52734 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨135308,0⟩ ⟨314935,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01224 {P : Nat → Prop} (L : Laws P) : AtRow P 31998 124416 :=
  makeRow L 31998 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨68342,0⟩ ⟨445417,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01225 {P : Nat → Prop} (L : Laws P) : AtRow P 114942 124416 :=
  makeRow L 114942 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨245489,0⟩ ⟨425527,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01226 {P : Nat → Prop} (L : Laws P) : AtRow P 68286 124416 :=
  makeRow L 68286 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨266402,0⟩ ⟨342583,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01227 {P : Nat → Prop} (L : Laws P) : AtRow P 109758 124416 :=
  makeRow L 109758 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨351626,0⟩ ⟨444567,236196⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01228 {P : Nat → Prop} (L : Laws P) : AtRow P 99390 124416 :=
  makeRow L 99390 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨302242,0⟩ ⟨397879,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01229 {P : Nat → Prop} (L : Laws P) : AtRow P 37182 124416 :=
  makeRow L 37182 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨134011,0⟩ ⟨287287,221184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01230 {P : Nat → Prop} (L : Laws P) : AtRow P 3774 124416 :=
  makeRow L 3774 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨12916,0⟩ ⟨151930,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01231 {P : Nat → Prop} (L : Laws P) : AtRow P 97086 124416 :=
  makeRow L 97086 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨373658,0⟩ ⟨262522,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01232 {P : Nat → Prop} (L : Laws P) : AtRow P 34878 124416 :=
  makeRow L 34878 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨79549,0⟩ ⟨188794,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01233 {P : Nat → Prop} (L : Laws P) : AtRow P 17598 124416 :=
  makeRow L 17598 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨56381,0⟩ ⟨404409,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01234 {P : Nat → Prop} (L : Laws P) : AtRow P 84990 124416 :=
  makeRow L 84990 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.O,.D,.D,.I,.I,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H]
    ⟨272279,0⟩ ⟨744559,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01235 {P : Nat → Prop} (L : Laws P) : AtRow P 50430 124416 :=
  makeRow L 50430 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨107708,0⟩ ⟨207226,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01236 {P : Nat → Prop} (L : Laws P) : AtRow P 112638 124416 :=
  makeRow L 112638 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨385345,0⟩ ⟨280954,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01237 {P : Nat → Prop} (L : Laws P) : AtRow P 89598 124416 :=
  makeRow L 89598 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨215281,0⟩ ⟨760941,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01238 {P : Nat → Prop} (L : Laws P) : AtRow P 27390 124416 :=
  makeRow L 27390 124416
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨87751,0⟩ ⟨539757,442368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01239 {P : Nat → Prop} (L : Laws P) : AtRow P 1830 124416 :=
  makeRow L 1830 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨7048,0⟩ ⟨149626,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01240 {P : Nat → Prop} (L : Laws P) : AtRow P 84774 124416 :=
  makeRow L 84774 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨326273,0⟩ ⟨794271,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01241 {P : Nat → Prop} (L : Laws P) : AtRow P 95142 124416 :=
  makeRow L 95142 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨289324,0⟩ ⟨260218,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01242 {P : Nat → Prop} (L : Laws P) : AtRow P 32934 124416 :=
  makeRow L 32934 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨66769,0⟩ ⟨186490,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01243 {P : Nat → Prop} (L : Laws P) : AtRow P 46758 124416 :=
  makeRow L 46758 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨168523,0⟩ ⟨649929,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01244 {P : Nat → Prop} (L : Laws P) : AtRow P 108966 124416 :=
  makeRow L 108966 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨392725,0⟩ ⟨886125,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01245 {P : Nat → Prop} (L : Laws P) : AtRow P 15654 124416 :=
  makeRow L 15654 124416
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨50153,0⟩ ⟨531831,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01246 {P : Nat → Prop} (L : Laws P) : AtRow P 87366 124416 :=
  makeRow L 87366 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨189140,0⟩ ⟨251002,147456⟩ (by decide) (by decide) (by decide) (by decide)

theorem l01247 {P : Nat → Prop} (L : Laws P) : AtRow P 56262 124416 :=
  makeRow L 56262 124416
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R]
    ⟨162404,0⟩ ⟨214138,147456⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
