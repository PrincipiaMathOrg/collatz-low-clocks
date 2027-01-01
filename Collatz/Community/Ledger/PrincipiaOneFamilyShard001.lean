import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l00096 {P : Nat → Prop} (L : Laws P) : AtRow P 1131 1728 :=
  makeRow L 1131 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨4298,0⟩ ⟨7239,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00097 {P : Nat → Prop} (L : Laws P) : AtRow P 555 1728 :=
  makeRow L 555 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨2111,0⟩ ⟨5781,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00098 {P : Nat → Prop} (L : Laws P) : AtRow P 1707 1728 :=
  makeRow L 1707 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨6485,0⟩ ⟨8697,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00099 {P : Nat → Prop} (L : Laws P) : AtRow P 15 1728 :=
  makeRow L 15 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨61,0⟩ ⟨5231,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00100 {P : Nat → Prop} (L : Laws P) : AtRow P 1167 1728 :=
  makeRow L 1167 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨3326,0⟩ ⟨8687,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00101 {P : Nat → Prop} (L : Laws P) : AtRow P 591 1728 :=
  makeRow L 591 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨2134,0⟩ ⟨6959,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00102 {P : Nat → Prop} (L : Laws P) : AtRow P 975 1728 :=
  makeRow L 975 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨3127,0⟩ ⟨8111,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00103 {P : Nat → Prop} (L : Laws P) : AtRow P 399 1728 :=
  makeRow L 399 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨1139,0⟩ ⟨6383,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00104 {P : Nat → Prop} (L : Laws P) : AtRow P 1551 1728 :=
  makeRow L 1551 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨5594,0⟩ ⟨9839,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00105 {P : Nat → Prop} (L : Laws P) : AtRow P 207 1728 :=
  makeRow L 207 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨500,0⟩ ⟨5807,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00106 {P : Nat → Prop} (L : Laws P) : AtRow P 1359 1728 :=
  makeRow L 1359 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨4357,0⟩ ⟨9263,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00107 {P : Nat → Prop} (L : Laws P) : AtRow P 783 1728 :=
  makeRow L 783 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨2512,0⟩ ⟨7535,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00108 {P : Nat → Prop} (L : Laws P) : AtRow P 1471 1728 :=
  makeRow L 1471 1728
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨5036,0⟩ ⟨8099,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00109 {P : Nat → Prop} (L : Laws P) : AtRow P 1039 1728 :=
  makeRow L 1039 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨3332,0⟩ ⟨8303,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00110 {P : Nat → Prop} (L : Laws P) : AtRow P 463 1728 :=
  makeRow L 463 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨991,0⟩ ⟨6575,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00111 {P : Nat → Prop} (L : Laws P) : AtRow P 1615 1728 :=
  makeRow L 1615 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨3686,0⟩ ⟨10031,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00112 {P : Nat → Prop} (L : Laws P) : AtRow P 271 1728 :=
  makeRow L 271 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨581,0⟩ ⟨5999,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00113 {P : Nat → Prop} (L : Laws P) : AtRow P 1423 1728 :=
  makeRow L 1423 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨4055,0⟩ ⟨9455,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00114 {P : Nat → Prop} (L : Laws P) : AtRow P 847 1728 :=
  makeRow L 847 1728
    [.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I]
    ⟨2449,0⟩ ⟨7727,5184⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00115 {P : Nat → Prop} (L : Laws P) : AtRow P 235 1728 :=
  makeRow L 235 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨896,0⟩ ⟨4971,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00116 {P : Nat → Prop} (L : Laws P) : AtRow P 1387 1728 :=
  makeRow L 1387 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨5270,0⟩ ⟨7887,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00117 {P : Nat → Prop} (L : Laws P) : AtRow P 811 1728 :=
  makeRow L 811 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨3083,0⟩ ⟨6429,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00118 {P : Nat → Prop} (L : Laws P) : AtRow P 1003 1728 :=
  makeRow L 1003 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨3812,0⟩ ⟨6915,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00119 {P : Nat → Prop} (L : Laws P) : AtRow P 427 1728 :=
  makeRow L 427 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨1625,0⟩ ⟨5457,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00120 {P : Nat → Prop} (L : Laws P) : AtRow P 1579 1728 :=
  makeRow L 1579 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨5999,0⟩ ⟨8373,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00121 {P : Nat → Prop} (L : Laws P) : AtRow P 870 3456 :=
  makeRow L 870 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨2791,0⟩ ⟨16429,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00122 {P : Nat → Prop} (L : Laws P) : AtRow P 2022 3456 :=
  makeRow L 2022 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨5761,0⟩ ⟨20803,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00123 {P : Nat → Prop} (L : Laws P) : AtRow P 3174 3456 :=
  makeRow L 3174 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨10172,0⟩ ⟨25177,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00124 {P : Nat → Prop} (L : Laws P) : AtRow P 102 3456 :=
  makeRow L 102 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨248,0⟩ ⟨13513,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00125 {P : Nat → Prop} (L : Laws P) : AtRow P 1254 3456 :=
  makeRow L 1254 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨3574,0⟩ ⟨17887,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00126 {P : Nat → Prop} (L : Laws P) : AtRow P 2406 3456 :=
  makeRow L 2406 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨5141,0⟩ ⟨22261,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00127 {P : Nat → Prop} (L : Laws P) : AtRow P 2790 3456 :=
  makeRow L 2790 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨7948,0⟩ ⟨23719,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00128 {P : Nat → Prop} (L : Laws P) : AtRow P 486 3456 :=
  makeRow L 486 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨1387,0⟩ ⟨14971,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00129 {P : Nat → Prop} (L : Laws P) : AtRow P 1638 3456 :=
  makeRow L 1638 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨5908,0⟩ ⟨19345,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00130 {P : Nat → Prop} (L : Laws P) : AtRow P 2902 3456 :=
  makeRow L 2902 3456
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨8267,0⟩ ⟨24143,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00131 {P : Nat → Prop} (L : Laws P) : AtRow P 1894 3456 :=
  makeRow L 1894 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨7295,0⟩ ⟨20317,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00132 {P : Nat → Prop} (L : Laws P) : AtRow P 3046 3456 :=
  makeRow L 3046 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨8677,0⟩ ⟨24691,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00133 {P : Nat → Prop} (L : Laws P) : AtRow P 742 3456 :=
  makeRow L 742 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨2116,0⟩ ⟨15943,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00134 {P : Nat → Prop} (L : Laws P) : AtRow P 1126 3456 :=
  makeRow L 1126 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨3611,0⟩ ⟨17401,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00135 {P : Nat → Prop} (L : Laws P) : AtRow P 2278 3456 :=
  makeRow L 2278 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨6490,0⟩ ⟨21775,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00136 {P : Nat → Prop} (L : Laws P) : AtRow P 3430 3456 :=
  makeRow L 3430 3456
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.H,.I]
    ⟨7328,0⟩ ⟨26149,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00137 {P : Nat → Prop} (L : Laws P) : AtRow P 2809 3456 :=
  makeRow L 2809 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨8002,0⟩ ⟨23791,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00138 {P : Nat → Prop} (L : Laws P) : AtRow P 505 3456 :=
  makeRow L 505 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨1441,0⟩ ⟨15043,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00139 {P : Nat → Prop} (L : Laws P) : AtRow P 1657 3456 :=
  makeRow L 1657 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨5312,0⟩ ⟨19417,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00140 {P : Nat → Prop} (L : Laws P) : AtRow P 121 3456 :=
  makeRow L 121 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨248,0⟩ ⟨13585,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00141 {P : Nat → Prop} (L : Laws P) : AtRow P 1273 3456 :=
  makeRow L 1273 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨3628,0⟩ ⟨17959,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00142 {P : Nat → Prop} (L : Laws P) : AtRow P 2425 3456 :=
  makeRow L 2425 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨4919,0⟩ ⟨22333,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00143 {P : Nat → Prop} (L : Laws P) : AtRow P 249 3456 :=
  makeRow L 249 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨712,0⟩ ⟨14071,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00144 {P : Nat → Prop} (L : Laws P) : AtRow P 1977 3456 :=
  makeRow L 1977 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.I]
    ⟨6337,0⟩ ⟨18339,11664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00145 {P : Nat → Prop} (L : Laws P) : AtRow P 1401 3456 :=
  makeRow L 1401 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨4492,0⟩ ⟨18445,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00146 {P : Nat → Prop} (L : Laws P) : AtRow P 2553 3456 :=
  makeRow L 2553 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨7273,0⟩ ⟨22819,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00147 {P : Nat → Prop} (L : Laws P) : AtRow P 1785 3456 :=
  makeRow L 1785 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨5086,0⟩ ⟨19903,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00148 {P : Nat → Prop} (L : Laws P) : AtRow P 2937 3456 :=
  makeRow L 2937 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨6275,0⟩ ⟨24277,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00149 {P : Nat → Prop} (L : Laws P) : AtRow P 633 3456 :=
  makeRow L 633 3456
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨2170,0⟩ ⟨15529,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00150 {P : Nat → Prop} (L : Laws P) : AtRow P 219 3456 :=
  makeRow L 219 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨470,0⟩ ⟨13957,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00151 {P : Nat → Prop} (L : Laws P) : AtRow P 1371 3456 :=
  makeRow L 1371 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨3907,0⟩ ⟨18331,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00152 {P : Nat → Prop} (L : Laws P) : AtRow P 2523 3456 :=
  makeRow L 2523 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨6823,0⟩ ⟨22705,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00153 {P : Nat → Prop} (L : Laws P) : AtRow P 1755 3456 :=
  makeRow L 1755 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨5626,0⟩ ⟨19789,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00154 {P : Nat → Prop} (L : Laws P) : AtRow P 2907 3456 :=
  makeRow L 2907 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨8281,0⟩ ⟨24163,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00155 {P : Nat → Prop} (L : Laws P) : AtRow P 603 3456 :=
  makeRow L 603 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨1720,0⟩ ⟨15415,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00156 {P : Nat → Prop} (L : Laws P) : AtRow P 987 3456 :=
  makeRow L 987 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨2408,0⟩ ⟨16873,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00157 {P : Nat → Prop} (L : Laws P) : AtRow P 2139 3456 :=
  makeRow L 2139 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨6094,0⟩ ⟨21247,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00158 {P : Nat → Prop} (L : Laws P) : AtRow P 3003 3456 :=
  makeRow L 3003 3456
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨8672,0⟩ ⟨24527,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00159 {P : Nat → Prop} (L : Laws P) : AtRow P 3291 3456 :=
  makeRow L 3291 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨7031,0⟩ ⟨25621,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00160 {P : Nat → Prop} (L : Laws P) : AtRow P 1887 3456 :=
  makeRow L 1887 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨6805,0⟩ ⟨16031,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00161 {P : Nat → Prop} (L : Laws P) : AtRow P 3039 3456 :=
  makeRow L 3039 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨9739,0⟩ ⟨19487,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00162 {P : Nat → Prop} (L : Laws P) : AtRow P 735 3456 :=
  makeRow L 735 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨2125,0⟩ ⟨12575,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00163 {P : Nat → Prop} (L : Laws P) : AtRow P 2463 3456 :=
  makeRow L 2463 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨8002,0⟩ ⟨19979,11664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00164 {P : Nat → Prop} (L : Laws P) : AtRow P 1095 3456 :=
  makeRow L 1095 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨3121,0⟩ ⟨17283,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00165 {P : Nat → Prop} (L : Laws P) : AtRow P 2247 3456 :=
  makeRow L 2247 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨7202,0⟩ ⟨21657,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00166 {P : Nat → Prop} (L : Laws P) : AtRow P 3399 3456 :=
  makeRow L 3399 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨9682,0⟩ ⟨26031,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00167 {P : Nat → Prop} (L : Laws P) : AtRow P 2631 3456 :=
  makeRow L 2631 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨7495,0⟩ ⟨23115,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00168 {P : Nat → Prop} (L : Laws P) : AtRow P 327 3456 :=
  makeRow L 327 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨934,0⟩ ⟨14367,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00169 {P : Nat → Prop} (L : Laws P) : AtRow P 1479 3456 :=
  makeRow L 1479 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨3161,0⟩ ⟨18741,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00170 {P : Nat → Prop} (L : Laws P) : AtRow P 1119 3456 :=
  makeRow L 1119 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨2392,0⟩ ⟨13727,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00171 {P : Nat → Prop} (L : Laws P) : AtRow P 2271 3456 :=
  makeRow L 2271 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨5459,0⟩ ⟨17183,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00172 {P : Nat → Prop} (L : Laws P) : AtRow P 3423 3456 :=
  makeRow L 3423 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨8227,0⟩ ⟨20639,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00173 {P : Nat → Prop} (L : Laws P) : AtRow P 2655 3456 :=
  makeRow L 2655 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨8509,0⟩ ⟨18335,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00174 {P : Nat → Prop} (L : Laws P) : AtRow P 351 3456 :=
  makeRow L 351 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨1256,0⟩ ⟨11423,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00175 {P : Nat → Prop} (L : Laws P) : AtRow P 1503 3456 :=
  makeRow L 1503 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨4574,0⟩ ⟨14879,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00176 {P : Nat → Prop} (L : Laws P) : AtRow P 1863 3456 :=
  makeRow L 1863 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨5308,0⟩ ⟨20199,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00177 {P : Nat → Prop} (L : Laws P) : AtRow P 3015 3456 :=
  makeRow L 3015 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨7247,0⟩ ⟨24573,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00178 {P : Nat → Prop} (L : Laws P) : AtRow P 711 3456 :=
  makeRow L 711 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨1711,0⟩ ⟨15825,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00179 {P : Nat → Prop} (L : Laws P) : AtRow P 1759 3456 :=
  makeRow L 1759 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨6022,0⟩ ⟨15647,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00180 {P : Nat → Prop} (L : Laws P) : AtRow P 2911 3456 :=
  makeRow L 2911 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨9329,0⟩ ⟨19103,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00181 {P : Nat → Prop} (L : Laws P) : AtRow P 607 3456 :=
  makeRow L 607 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨1948,0⟩ ⟨12191,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00182 {P : Nat → Prop} (L : Laws P) : AtRow P 175 3456 :=
  makeRow L 175 3456
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I]
    ⟨628,0⟩ ⟨13789,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00183 {P : Nat → Prop} (L : Laws P) : AtRow P 967 3456 :=
  makeRow L 967 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨1963,0⟩ ⟨16797,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00184 {P : Nat → Prop} (L : Laws P) : AtRow P 2119 3456 :=
  makeRow L 2119 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨6037,0⟩ ⟨21171,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00185 {P : Nat → Prop} (L : Laws P) : AtRow P 3271 3456 :=
  makeRow L 3271 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨7862,0⟩ ⟨25545,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00186 {P : Nat → Prop} (L : Laws P) : AtRow P 199 3456 :=
  makeRow L 199 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨641,0⟩ ⟨13881,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00187 {P : Nat → Prop} (L : Laws P) : AtRow P 1351 3456 :=
  makeRow L 1351 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨3850,0⟩ ⟨18255,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00188 {P : Nat → Prop} (L : Laws P) : AtRow P 2503 3456 :=
  makeRow L 2503 3456
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨5348,0⟩ ⟨22629,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00189 {P : Nat → Prop} (L : Laws P) : AtRow P 991 3456 :=
  makeRow L 991 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨3178,0⟩ ⟨13343,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00190 {P : Nat → Prop} (L : Laws P) : AtRow P 2143 3456 :=
  makeRow L 2143 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨4579,0⟩ ⟨16799,10368⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00191 {P : Nat → Prop} (L : Laws P) : AtRow P 3295 3456 :=
  makeRow L 3295 3456
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨8573,0⟩ ⟨20255,10368⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
