import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l09312 {P : Nat → Prop} (L : Laws P) : AtRow P 61446 248832 :=
  makeRow L 61446 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨210214,0⟩ ⟨883567,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09313 {P : Nat → Prop} (L : Laws P) : AtRow P 197382 248832 :=
  makeRow L 197382 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨759665,0⟩ ⟨953000,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09314 {P : Nat → Prop} (L : Laws P) : AtRow P 3846 248832 :=
  makeRow L 3846 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨14056,0⟩ ⟨539657,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09315 {P : Nat → Prop} (L : Laws P) : AtRow P 169734 248832 :=
  makeRow L 169734 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨344102,0⟩ ⟨893951,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09316 {P : Nat → Prop} (L : Laws P) : AtRow P 168870 248832 :=
  makeRow L 168870 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨456467,0⟩ ⟨1189475,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09317 {P : Nat → Prop} (L : Laws P) : AtRow P 85926 248832 :=
  makeRow L 85926 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨206458,0⟩ ⟨953279,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09318 {P : Nat → Prop} (L : Laws P) : AtRow P 89382 248832 :=
  makeRow L 89382 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨286349,0⟩ ⟨901907,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09319 {P : Nat → Prop} (L : Laws P) : AtRow P 58278 248832 :=
  makeRow L 58278 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨170519,0⟩ ⟨874547,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09320 {P : Nat → Prop} (L : Laws P) : AtRow P 99750 248832 :=
  makeRow L 99750 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨319564,0⟩ ⟨1045749,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09321 {P : Nat → Prop} (L : Laws P) : AtRow P 224166 248832 :=
  makeRow L 224166 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨807913,0⟩ ⟨1346939,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09322 {P : Nat → Prop} (L : Laws P) : AtRow P 21414 248832 :=
  makeRow L 21414 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨83546,0⟩ ⟨769571,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09323 {P : Nat → Prop} (L : Laws P) : AtRow P 104358 248832 :=
  makeRow L 104358 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨282088,0⟩ ⟨1005767,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09324 {P : Nat → Prop} (L : Laws P) : AtRow P 132870 248832 :=
  makeRow L 132870 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨269368,0⟩ ⟨815219,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09325 {P : Nat → Prop} (L : Laws P) : AtRow P 169158 248832 :=
  makeRow L 169158 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨578702,0⟩ ⟨1410719,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09326 {P : Nat → Prop} (L : Laws P) : AtRow P 86214 248832 :=
  makeRow L 86214 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨294946,0⟩ ⟨1130783,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09327 {P : Nat → Prop} (L : Laws P) : AtRow P 106950 248832 :=
  makeRow L 106950 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨260479,0⟩ ⟨1350863,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09328 {P : Nat → Prop} (L : Laws P) : AtRow P 231366 248832 :=
  makeRow L 231366 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨751324,0⟩ ⟨1823255,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09329 {P : Nat → Prop} (L : Laws P) : AtRow P 138054 248832 :=
  makeRow L 138054 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨354220,0⟩ ⟨1101721,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09330 {P : Nat → Prop} (L : Laws P) : AtRow P 30486 248832 :=
  makeRow L 30486 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨97669,0⟩ ⟨1060539,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09331 {P : Nat → Prop} (L : Laws P) : AtRow P 154902 248832 :=
  makeRow L 154902 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨503021,0⟩ ⟨1532932,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09332 {P : Nat → Prop} (L : Laws P) : AtRow P 71958 248832 :=
  makeRow L 71958 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨172897,0⟩ ⟨1218004,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09333 {P : Nat → Prop} (L : Laws P) : AtRow P 196374 248832 :=
  makeRow L 196374 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨629110,0⟩ ⟨1690395,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09334 {P : Nat → Prop} (L : Laws P) : AtRow P 104214 248832 :=
  makeRow L 104214 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨333865,0⟩ ⟨1340475,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09335 {P : Nat → Prop} (L : Laws P) : AtRow P 228630 248832 :=
  makeRow L 228630 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨463501,0⟩ ⟨1812868,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09336 {P : Nat → Prop} (L : Laws P) : AtRow P 233238 248832 :=
  makeRow L 233238 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨747208,0⟩ ⟨1830363,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09337 {P : Nat → Prop} (L : Laws P) : AtRow P 114966 248832 :=
  makeRow L 114966 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨310762,0⟩ ⟨485065,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09338 {P : Nat → Prop} (L : Laws P) : AtRow P 239382 248832 :=
  makeRow L 239382 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨766891,0⟩ ⟨1853691,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09339 {P : Nat → Prop} (L : Laws P) : AtRow P 4374 248832 :=
  makeRow L 4374 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨8870,0⟩ ⟨961396,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09340 {P : Nat → Prop} (L : Laws P) : AtRow P 128790 248832 :=
  makeRow L 128790 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨412597,0⟩ ⟨1433787,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09341 {P : Nat → Prop} (L : Laws P) : AtRow P 36630 248832 :=
  makeRow L 36630 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨117352,0⟩ ⟨963437,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09342 {P : Nat → Prop} (L : Laws P) : AtRow P 161046 248832 :=
  makeRow L 161046 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨326489,0⟩ ⟨1383341,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09343 {P : Nat → Prop} (L : Laws P) : AtRow P 198 248832 :=
  makeRow L 198 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨767,0⟩ ⟨840479,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09344 {P : Nat → Prop} (L : Laws P) : AtRow P 124614 248832 :=
  makeRow L 124614 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨461461,0⟩ ⟨1260383,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09345 {P : Nat → Prop} (L : Laws P) : AtRow P 41670 248832 :=
  makeRow L 41670 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨126719,0⟩ ⟨980447,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09346 {P : Nat → Prop} (L : Laws P) : AtRow P 166086 248832 :=
  makeRow L 166086 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨455068,0⟩ ⟨1400351,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09347 {P : Nat → Prop} (L : Laws P) : AtRow P 83142 248832 :=
  makeRow L 83142 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨224740,0⟩ ⟨1120415,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09348 {P : Nat → Prop} (L : Laws P) : AtRow P 207558 248832 :=
  makeRow L 207558 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨420782,0⟩ ⟨1540319,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09349 {P : Nat → Prop} (L : Laws P) : AtRow P 14022 248832 :=
  makeRow L 14022 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨28817,0⟩ ⟨887135,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09350 {P : Nat → Prop} (L : Laws P) : AtRow P 138438 248832 :=
  makeRow L 138438 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨332629,0⟩ ⟨1307039,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09351 {P : Nat → Prop} (L : Laws P) : AtRow P 48582 248832 :=
  makeRow L 48582 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨98492,0⟩ ⟨846935,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09352 {P : Nat → Prop} (L : Laws P) : AtRow P 110790 248832 :=
  makeRow L 110790 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨256129,0⟩ ⟨1213727,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09353 {P : Nat → Prop} (L : Laws P) : AtRow P 235206 248832 :=
  makeRow L 235206 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨859268,0⟩ ⟨1633631,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09354 {P : Nat → Prop} (L : Laws P) : AtRow P 156582 248832 :=
  makeRow L 156582 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨597017,0⟩ ⟨1154483,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09355 {P : Nat → Prop} (L : Laws P) : AtRow P 239526 248832 :=
  makeRow L 239526 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨819434,0⟩ ⟨1390679,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09356 {P : Nat → Prop} (L : Laws P) : AtRow P 118566 248832 :=
  makeRow L 118566 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨427324,0⟩ ⟨784670,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09357 {P : Nat → Prop} (L : Laws P) : AtRow P 7974 248832 :=
  makeRow L 7974 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨19162,0⟩ ⟨548474,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09358 {P : Nat → Prop} (L : Laws P) : AtRow P 132390 248832 :=
  makeRow L 132390 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨424130,0⟩ ⟨1085591,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09359 {P : Nat → Prop} (L : Laws P) : AtRow P 12582 248832 :=
  makeRow L 12582 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨45970,0⟩ ⟨522830,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09360 {P : Nat → Prop} (L : Laws P) : AtRow P 136998 248832 :=
  makeRow L 136998 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨493754,0⟩ ⟨824036,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09361 {P : Nat → Prop} (L : Laws P) : AtRow P 32454 248832 :=
  makeRow L 32454 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨118567,0⟩ ⟨843861,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09362 {P : Nat → Prop} (L : Laws P) : AtRow P 156870 248832 :=
  makeRow L 156870 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨458989,0⟩ ⟨1369247,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09363 {P : Nat → Prop} (L : Laws P) : AtRow P 115398 248832 :=
  makeRow L 115398 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨394786,0⟩ ⟨1092693,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09364 {P : Nat → Prop} (L : Laws P) : AtRow P 239814 248832 :=
  makeRow L 239814 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨648232,0⟩ ⟨1649183,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09365 {P : Nat → Prop} (L : Laws P) : AtRow P 86022 248832 :=
  makeRow L 86022 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨310033,0⟩ ⟨953551,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09366 {P : Nat → Prop} (L : Laws P) : AtRow P 23814 248832 :=
  makeRow L 23814 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨91658,0⟩ ⟨363529,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09367 {P : Nat → Prop} (L : Laws P) : AtRow P 148230 248832 :=
  makeRow L 148230 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨400676,0⟩ ⟨848024,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09368 {P : Nat → Prop} (L : Laws P) : AtRow P 9990 248832 :=
  makeRow L 9990 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨20255,0⟩ ⟨552779,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09369 {P : Nat → Prop} (L : Laws P) : AtRow P 134406 248832 :=
  makeRow L 134406 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨484412,0⟩ ⟨510985,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09370 {P : Nat → Prop} (L : Laws P) : AtRow P 196614 248832 :=
  makeRow L 196614 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨597893,0⟩ ⟨1268479,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09371 {P : Nat → Prop} (L : Laws P) : AtRow P 113958 248832 :=
  makeRow L 113958 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨365081,0⟩ ⟨1033103,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09372 {P : Nat → Prop} (L : Laws P) : AtRow P 238374 248832 :=
  makeRow L 238374 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨870842,0⟩ ⟨1040549,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09373 {P : Nat → Prop} (L : Laws P) : AtRow P 104958 248832 :=
  makeRow L 104958 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨378280,0⟩ ⟨1007475,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09374 {P : Nat → Prop} (L : Laws P) : AtRow P 229374 248832 :=
  makeRow L 229374 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I]
    ⟨523136,0⟩ ⟨1815691,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09375 {P : Nat → Prop} (L : Laws P) : AtRow P 56574 248832 :=
  makeRow L 56574 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨120830,0⟩ ⟨434847,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09376 {P : Nat → Prop} (L : Laws P) : AtRow P 70398 248832 :=
  makeRow L 70398 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨225532,0⟩ ⟨319231,248832⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09377 {P : Nat → Prop} (L : Laws P) : AtRow P 194814 248832 :=
  makeRow L 194814 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨416075,0⟩ ⟨631677,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09378 {P : Nat → Prop} (L : Laws P) : AtRow P 34110 248832 :=
  makeRow L 34110 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨109279,0⟩ ⟨1074299,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09379 {P : Nat → Prop} (L : Laws P) : AtRow P 199998 248832 :=
  makeRow L 199998 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨640720,0⟩ ⟨1704155,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09380 {P : Nat → Prop} (L : Laws P) : AtRow P 227646 248832 :=
  makeRow L 227646 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨623738,0⟩ ⟨1809131,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09381 {P : Nat → Prop} (L : Laws P) : AtRow P 12798 248832 :=
  makeRow L 12798 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨41564,0⟩ ⟨745035,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09382 {P : Nat → Prop} (L : Laws P) : AtRow P 95742 248832 :=
  makeRow L 95742 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨345065,0⟩ ⟨981231,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09383 {P : Nat → Prop} (L : Laws P) : AtRow P 220158 248832 :=
  makeRow L 220158 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨705305,0⟩ ⟨1406973,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09384 {P : Nat → Prop} (L : Laws P) : AtRow P 75006 248832 :=
  makeRow L 75006 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨160196,0⟩ ⟨461091,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09385 {P : Nat → Prop} (L : Laws P) : AtRow P 19710 248832 :=
  makeRow L 19710 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨42098,0⟩ ⟨382359,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09386 {P : Nat → Prop} (L : Laws P) : AtRow P 185598 248832 :=
  makeRow L 185598 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨396392,0⟩ ⟨618555,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09387 {P : Nat → Prop} (L : Laws P) : AtRow P 81918 248832 :=
  makeRow L 81918 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I]
    ⟨221432,0⟩ ⟨1255819,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09388 {P : Nat → Prop} (L : Laws P) : AtRow P 206334 248832 :=
  makeRow L 206334 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨705883,0⟩ ⟨1296159,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09389 {P : Nat → Prop} (L : Laws P) : AtRow P 123390 248832 :=
  makeRow L 123390 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨422128,0⟩ ⟨1059963,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09390 {P : Nat → Prop} (L : Laws P) : AtRow P 247806 248832 :=
  makeRow L 247806 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I]
    ⟨595409,0⟩ ⟨1885675,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09391 {P : Nat → Prop} (L : Laws P) : AtRow P 70870 248832 :=
  makeRow L 70870 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨227044,0⟩ ⟨539499,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09392 {P : Nat → Prop} (L : Laws P) : AtRow P 195286 248832 :=
  makeRow L 195286 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨417083,0⟩ ⟨632349,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09393 {P : Nat → Prop} (L : Laws P) : AtRow P 112342 248832 :=
  makeRow L 112342 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨239936,0⟩ ⟨514251,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09394 {P : Nat → Prop} (L : Laws P) : AtRow P 236758 248832 :=
  makeRow L 236758 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨758485,0⟩ ⟨819435,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09395 {P : Nat → Prop} (L : Laws P) : AtRow P 2758 248832 :=
  makeRow L 2758 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨9944,0⟩ ⟨754773,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09396 {P : Nat → Prop} (L : Laws P) : AtRow P 127174 248832 :=
  makeRow L 127174 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨348451,0⟩ ⟨1269023,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09397 {P : Nat → Prop} (L : Laws P) : AtRow P 134086 248832 :=
  makeRow L 134086 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨362444,0⟩ ⟨1090421,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09398 {P : Nat → Prop} (L : Laws P) : AtRow P 51142 248832 :=
  makeRow L 51142 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨196834,0⟩ ⟨854225,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09399 {P : Nat → Prop} (L : Laws P) : AtRow P 71878 248832 :=
  makeRow L 71878 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨259057,0⟩ ⟨1082399,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09400 {P : Nat → Prop} (L : Laws P) : AtRow P 196294 248832 :=
  makeRow L 196294 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨596920,0⟩ ⟨1335381,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09401 {P : Nat → Prop} (L : Laws P) : AtRow P 113350 248832 :=
  makeRow L 113350 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨344693,0⟩ ⟨1086549,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09402 {P : Nat → Prop} (L : Laws P) : AtRow P 237766 248832 :=
  makeRow L 237766 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨542275,0⟩ ⟨1642271,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09403 {P : Nat → Prop} (L : Laws P) : AtRow P 7366 248832 :=
  makeRow L 7366 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨17701,0⟩ ⟨864671,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09404 {P : Nat → Prop} (L : Laws P) : AtRow P 66982 248832 :=
  makeRow L 66982 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨214588,0⟩ ⟨899331,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09405 {P : Nat → Prop} (L : Laws P) : AtRow P 191398 248832 :=
  makeRow L 191398 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨689815,0⟩ ⟨1253627,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09406 {P : Nat → Prop} (L : Laws P) : AtRow P 15142 248832 :=
  makeRow L 15142 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨54577,0⟩ ⟨563782,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09407 {P : Nat → Prop} (L : Laws P) : AtRow P 139558 248832 :=
  makeRow L 139558 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨362966,0⟩ ⟨1106003,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09408 {P : Nat → Prop} (L : Laws P) : AtRow P 98086 248832 :=
  makeRow L 98086 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨235675,0⟩ ⟨740929,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09409 {P : Nat → Prop} (L : Laws P) : AtRow P 222502 248832 :=
  makeRow L 222502 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨712814,0⟩ ⟨1342199,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09410 {P : Nat → Prop} (L : Laws P) : AtRow P 74182 248832 :=
  makeRow L 74182 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨253784,0⟩ ⟨646030,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09411 {P : Nat → Prop} (L : Laws P) : AtRow P 198598 248832 :=
  makeRow L 198598 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨603926,0⟩ ⟨1274129,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09412 {P : Nat → Prop} (L : Laws P) : AtRow P 142654 248832 :=
  makeRow L 142654 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨457012,0⟩ ⟨1486427,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09413 {P : Nat → Prop} (L : Laws P) : AtRow P 225598 248832 :=
  makeRow L 225598 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨609806,0⟩ ⟨1801355,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09414 {P : Nat → Prop} (L : Laws P) : AtRow P 38974 248832 :=
  makeRow L 38974 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨94924,0⟩ ⟨614681,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09415 {P : Nat → Prop} (L : Laws P) : AtRow P 163390 248832 :=
  makeRow L 163390 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨331241,0⟩ ⟨927501,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09416 {P : Nat → Prop} (L : Laws P) : AtRow P 80446 248832 :=
  makeRow L 80446 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨289937,0⟩ ⟨740877,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09417 {P : Nat → Prop} (L : Laws P) : AtRow P 204862 248832 :=
  makeRow L 204862 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨622975,0⟩ ⟨968975,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09418 {P : Nat → Prop} (L : Laws P) : AtRow P 33790 248832 :=
  makeRow L 33790 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I]
    ⟨108254,0⟩ ⟨1073083,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09419 {P : Nat → Prop} (L : Laws P) : AtRow P 158206 248832 :=
  makeRow L 158206 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨427642,0⟩ ⟨1545476,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09420 {P : Nat → Prop} (L : Laws P) : AtRow P 36094 248832 :=
  makeRow L 36094 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨77090,0⟩ ⟨405687,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09421 {P : Nat → Prop} (L : Laws P) : AtRow P 160510 248832 :=
  makeRow L 160510 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨514216,0⟩ ⟨1165669,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09422 {P : Nat → Prop} (L : Laws P) : AtRow P 15166 248832 :=
  makeRow L 15166 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨34592,0⟩ ⟨890997,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09423 {P : Nat → Prop} (L : Laws P) : AtRow P 139582 248832 :=
  makeRow L 139582 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨335378,0⟩ ⟨1474763,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09424 {P : Nat → Prop} (L : Laws P) : AtRow P 98110 248832 :=
  makeRow L 98110 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨310730,0⟩ ⟨1170933,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09425 {P : Nat → Prop} (L : Laws P) : AtRow P 222526 248832 :=
  makeRow L 222526 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨712891,0⟩ ⟨1789691,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09426 {P : Nat → Prop} (L : Laws P) : AtRow P 35902 248832 :=
  makeRow L 35902 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨92120,0⟩ ⟨608120,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09427 {P : Nat → Prop} (L : Laws P) : AtRow P 201790 248832 :=
  makeRow L 201790 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨582472,0⟩ ⟨962414,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09428 {P : Nat → Prop} (L : Laws P) : AtRow P 5950 248832 :=
  makeRow L 5950 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨14299,0⟩ ⟨967379,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09429 {P : Nat → Prop} (L : Laws P) : AtRow P 130366 248832 :=
  makeRow L 130366 248832
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨417646,0⟩ ⟨1439771,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09430 {P : Nat → Prop} (L : Laws P) : AtRow P 201430 248832 :=
  makeRow L 201430 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨430205,0⟩ ⟨641097,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09431 {P : Nat → Prop} (L : Laws P) : AtRow P 118486 248832 :=
  makeRow L 118486 248832
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨253058,0⟩ ⟨522999,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09432 {P : Nat → Prop} (L : Laws P) : AtRow P 5446 248832 :=
  makeRow L 5446 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨15938,0⟩ ⟨543074,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09433 {P : Nat → Prop} (L : Laws P) : AtRow P 171334 248832 :=
  makeRow L 171334 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨659414,0⟩ ⟨897368,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09434 {P : Nat → Prop} (L : Laws P) : AtRow P 216262 248832 :=
  makeRow L 216262 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨584570,0⟩ ⟨1569695,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09435 {P : Nat → Prop} (L : Laws P) : AtRow P 68518 248832 :=
  makeRow L 68518 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨178205,0⟩ ⟨903707,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09436 {P : Nat → Prop} (L : Laws P) : AtRow P 234406 248832 :=
  makeRow L 234406 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨633614,0⟩ ⟨1376099,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09437 {P : Nat → Prop} (L : Laws P) : AtRow P 224038 248832 :=
  makeRow L 224038 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨690583,0⟩ ⟨1009931,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09438 {P : Nat → Prop} (L : Laws P) : AtRow P 30502 248832 :=
  makeRow L 30502 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨78265,0⟩ ⟨397725,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09439 {P : Nat → Prop} (L : Laws P) : AtRow P 154918 248832 :=
  makeRow L 154918 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨496301,0⟩ ⟨807502,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09440 {P : Nat → Prop} (L : Laws P) : AtRow P 123814 248832 :=
  makeRow L 123814 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨286238,0⟩ ⟨1061171,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09441 {P : Nat → Prop} (L : Laws P) : AtRow P 197542 248832 :=
  makeRow L 197542 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨600715,0⟩ ⟨1271123,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09442 {P : Nat → Prop} (L : Laws P) : AtRow P 114598 248832 :=
  makeRow L 114598 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨413023,0⟩ ⟨1034927,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09443 {P : Nat → Prop} (L : Laws P) : AtRow P 4294 248832 :=
  makeRow L 4294 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨8947,0⟩ ⟨854303,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09444 {P : Nat → Prop} (L : Laws P) : AtRow P 128710 248832 :=
  makeRow L 128710 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨440327,0⟩ ⟨1006781,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09445 {P : Nat → Prop} (L : Laws P) : AtRow P 45766 248832 :=
  makeRow L 45766 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨174139,0⟩ ⟨1047463,884736⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09446 {P : Nat → Prop} (L : Laws P) : AtRow P 170182 248832 :=
  makeRow L 170182 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨613351,0⟩ ⟨1414175,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09447 {P : Nat → Prop} (L : Laws P) : AtRow P 97606 248832 :=
  makeRow L 97606 248832
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨333919,0⟩ ⟨923837,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09448 {P : Nat → Prop} (L : Laws P) : AtRow P 105382 248832 :=
  makeRow L 105382 248832
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨365440,0⟩ ⟨1008683,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09449 {P : Nat → Prop} (L : Laws P) : AtRow P 51985 248832 :=
  makeRow L 51985 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨111029,0⟩ ⟨428313,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09450 {P : Nat → Prop} (L : Laws P) : AtRow P 176401 248832 :=
  makeRow L 176401 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨452611,0⟩ ⟨1210921,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09451 {P : Nat → Prop} (L : Laws P) : AtRow P 93457 248832 :=
  makeRow L 93457 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨299404,0⟩ ⟨974725,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09452 {P : Nat → Prop} (L : Laws P) : AtRow P 217873 248832 :=
  makeRow L 217873 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨465323,0⟩ ⟨664509,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09453 {P : Nat → Prop} (L : Laws P) : AtRow P 190441 248832 :=
  makeRow L 190441 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨610103,0⟩ ⟨878548,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09454 {P : Nat → Prop} (L : Laws P) : AtRow P 17641 248832 :=
  makeRow L 17641 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨37679,0⟩ ⟨379413,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09455 {P : Nat → Prop} (L : Laws P) : AtRow P 142057 248832 :=
  makeRow L 142057 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨287993,0⟩ ⟨586335,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09456 {P : Nat → Prop} (L : Laws P) : AtRow P 79849 248832 :=
  makeRow L 79849 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨255809,0⟩ ⟨657364,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09457 {P : Nat → Prop} (L : Laws P) : AtRow P 204265 248832 :=
  makeRow L 204265 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨663319,0⟩ ⟨1290267,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09458 {P : Nat → Prop} (L : Laws P) : AtRow P 8425 248832 :=
  makeRow L 8425 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨17996,0⟩ ⟨366291,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09459 {P : Nat → Prop} (L : Laws P) : AtRow P 132841 248832 :=
  makeRow L 132841 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨425575,0⟩ ⟨572511,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09460 {P : Nat → Prop} (L : Laws P) : AtRow P 91369 248832 :=
  makeRow L 91369 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨195143,0⟩ ⟨484389,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09461 {P : Nat → Prop} (L : Laws P) : AtRow P 215785 248832 :=
  makeRow L 215785 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨738215,0⟩ ⟨696927,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09462 {P : Nat → Prop} (L : Laws P) : AtRow P 29161 248832 :=
  makeRow L 29161 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨78827,0⟩ ⟨791631,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09463 {P : Nat → Prop} (L : Laws P) : AtRow P 153577 248832 :=
  makeRow L 153577 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨492005,0⟩ ⟨1527899,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09464 {P : Nat → Prop} (L : Laws P) : AtRow P 70633 248832 :=
  makeRow L 70633 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨190928,0⟩ ⟨1212971,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09465 {P : Nat → Prop} (L : Laws P) : AtRow P 195049 248832 :=
  makeRow L 195049 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨468649,0⟩ ⟨1264023,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09466 {P : Nat → Prop} (L : Laws P) : AtRow P 152281 248832 :=
  makeRow L 152281 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨411626,0⟩ ⟨1353759,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09467 {P : Nat → Prop} (L : Laws P) : AtRow P 69337 248832 :=
  makeRow L 69337 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨249899,0⟩ ⟨1073823,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09468 {P : Nat → Prop} (L : Laws P) : AtRow P 235225 248832 :=
  makeRow L 235225 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨565180,0⟩ ⟨1633695,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09469 {P : Nat → Prop} (L : Laws P) : AtRow P 162649 248832 :=
  makeRow L 162649 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨594200,0⟩ ⟨878819,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09470 {P : Nat → Prop} (L : Laws P) : AtRow P 245593 248832 :=
  makeRow L 245593 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨885137,0⟩ ⟨1055966,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09471 {P : Nat → Prop} (L : Laws P) : AtRow P 94393 248832 :=
  makeRow L 94393 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨255152,0⟩ ⟨977389,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09472 {P : Nat → Prop} (L : Laws P) : AtRow P 218809 248832 :=
  makeRow L 218809 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨674465,0⟩ ⟨1578292,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09473 {P : Nat → Prop} (L : Laws P) : AtRow P 60121 248832 :=
  makeRow L 60121 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨231391,0⟩ ⟨1042719,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09474 {P : Nat → Prop} (L : Laws P) : AtRow P 184537 248832 :=
  makeRow L 184537 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨539939,0⟩ ⟨1462624,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09475 {P : Nat → Prop} (L : Laws P) : AtRow P 104665 248832 :=
  makeRow L 104665 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨238712,0⟩ ⟨1193056,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09476 {P : Nat → Prop} (L : Laws P) : AtRow P 229081 248832 :=
  makeRow L 229081 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨565540,0⟩ ⟨1612959,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09477 {P : Nat → Prop} (L : Laws P) : AtRow P 128281 248832 :=
  makeRow L 128281 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨462337,0⟩ ⟨893899,589824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09478 {P : Nat → Prop} (L : Laws P) : AtRow P 66073 248832 :=
  makeRow L 66073 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨241385,0⟩ ⟨896743,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09479 {P : Nat → Prop} (L : Laws P) : AtRow P 57105 248832 :=
  makeRow L 57105 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨121964,0⟩ ⟨435603,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09480 {P : Nat → Prop} (L : Laws P) : AtRow P 181521 248832 :=
  makeRow L 181521 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨581527,0⟩ ⟨968297,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09481 {P : Nat → Prop} (L : Laws P) : AtRow P 75537 248832 :=
  makeRow L 75537 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨161330,0⟩ ⟨461847,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09482 {P : Nat → Prop} (L : Laws P) : AtRow P 199953 248832 :=
  makeRow L 199953 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨640576,0⟩ ⟨1009769,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09483 {P : Nat → Prop} (L : Laws P) : AtRow P 27153 248832 :=
  makeRow L 27153 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I]
    ⟨94165,0⟩ ⟨1047883,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09484 {P : Nat → Prop} (L : Laws P) : AtRow P 11025 248832 :=
  makeRow L 11025 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨23549,0⟩ ⟨369993,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09485 {P : Nat → Prop} (L : Laws P) : AtRow P 135441 248832 :=
  makeRow L 135441 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨488143,0⟩ ⟨864617,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09486 {P : Nat → Prop} (L : Laws P) : AtRow P 107793 248832 :=
  makeRow L 107793 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨345331,0⟩ ⟨802409,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09487 {P : Nat → Prop} (L : Laws P) : AtRow P 232209 248832 :=
  makeRow L 232209 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨495941,0⟩ ⟨684921,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09488 {P : Nat → Prop} (L : Laws P) : AtRow P 47313 248832 :=
  makeRow L 47313 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H]
    ⟨182098,0⟩ ⟨1124429,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09489 {P : Nat → Prop} (L : Laws P) : AtRow P 213201 248832 :=
  makeRow L 213201 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H]
    ⟨512263,0⟩ ⟨1754285,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09490 {P : Nat → Prop} (L : Laws P) : AtRow P 199185 248832 :=
  makeRow L 199185 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨690724,0⟩ ⟨1701067,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09491 {P : Nat → Prop} (L : Laws P) : AtRow P 116241 248832 :=
  makeRow L 116241 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨372395,0⟩ ⟨1386139,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09492 {P : Nat → Prop} (L : Laws P) : AtRow P 51945 248832 :=
  makeRow L 51945 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨160121,0⟩ ⟨451167,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09493 {P : Nat → Prop} (L : Laws P) : AtRow P 176361 248832 :=
  makeRow L 176361 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨376664,0⟩ ⟨605403,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09494 {P : Nat → Prop} (L : Laws P) : AtRow P 93417 248832 :=
  makeRow L 93417 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨199517,0⟩ ⟨487305,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09495 {P : Nat → Prop} (L : Laws P) : AtRow P 217833 248832 :=
  makeRow L 217833 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨785089,0⟩ ⟨699999,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09496 {P : Nat → Prop} (L : Laws P) : AtRow P 148713 248832 :=
  makeRow L 148713 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨317615,0⟩ ⟨566037,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09497 {P : Nat → Prop} (L : Laws P) : AtRow P 65769 248832 :=
  makeRow L 65769 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨140468,0⟩ ⟨447939,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09498 {P : Nat → Prop} (L : Laws P) : AtRow P 38121 248832 :=
  makeRow L 38121 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨81419,0⟩ ⟨408573,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09499 {P : Nat → Prop} (L : Laws P) : AtRow P 121065 248832 :=
  makeRow L 121065 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨258566,0⟩ ⟨526671,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09500 {P : Nat → Prop} (L : Laws P) : AtRow P 42729 248832 :=
  makeRow L 42729 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨136891,0⟩ ⟨777499,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09501 {P : Nat → Prop} (L : Laws P) : AtRow P 167145 248832 :=
  makeRow L 167145 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨356981,0⟩ ⟨592281,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09502 {P : Nat → Prop} (L : Laws P) : AtRow P 84201 248832 :=
  makeRow L 84201 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨179834,0⟩ ⟨474183,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09503 {P : Nat → Prop} (L : Laws P) : AtRow P 15081 248832 :=
  makeRow L 15081 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨51598,0⟩ ⟨1002049,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09504 {P : Nat → Prop} (L : Laws P) : AtRow P 139497 248832 :=
  makeRow L 139497 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨297932,0⟩ ⟨552915,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09505 {P : Nat → Prop} (L : Laws P) : AtRow P 56553 248832 :=
  makeRow L 56553 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨120785,0⟩ ⟨434817,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09506 {P : Nat → Prop} (L : Laws P) : AtRow P 180969 248832 :=
  makeRow L 180969 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨434819,0⟩ ⟨1631905,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09507 {P : Nat → Prop} (L : Laws P) : AtRow P 97305 248832 :=
  makeRow L 97305 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨311731,0⟩ ⟨1168215,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09508 {P : Nat → Prop} (L : Laws P) : AtRow P 221721 248832 :=
  makeRow L 221721 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨853337,0⟩ ⟨1339975,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09509 {P : Nat → Prop} (L : Laws P) : AtRow P 35097 248832 :=
  makeRow L 35097 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨126496,0⟩ ⟨606401,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09510 {P : Nat → Prop} (L : Laws P) : AtRow P 90393 248832 :=
  makeRow L 90393 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨357457,0⟩ ⟨724499,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09511 {P : Nat → Prop} (L : Laws P) : AtRow P 28185 248832 :=
  makeRow L 28185 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨67723,0⟩ ⟨788851,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09512 {P : Nat → Prop} (L : Laws P) : AtRow P 150873 248832 :=
  makeRow L 150873 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨543760,0⟩ ⟨532941,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09513 {P : Nat → Prop} (L : Laws P) : AtRow P 245049 248832 :=
  makeRow L 245049 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨496787,0⟩ ⟨703203,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09514 {P : Nat → Prop} (L : Laws P) : AtRow P 217401 248832 :=
  makeRow L 217401 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨661105,0⟩ ⟨1243291,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09515 {P : Nat → Prop} (L : Laws P) : AtRow P 186297 248832 :=
  makeRow L 186297 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨596827,0⟩ ⟨1031419,589824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09516 {P : Nat → Prop} (L : Laws P) : AtRow P 124089 248832 :=
  makeRow L 124089 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I]
    ⟨447229,0⟩ ⟨1061953,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09517 {P : Nat → Prop} (L : Laws P) : AtRow P 218553 248832 :=
  makeRow L 218553 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨443072,0⟩ ⟨1330955,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09518 {P : Nat → Prop} (L : Laws P) : AtRow P 45753 248832 :=
  makeRow L 45753 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨167152,0⟩ ⟨994228,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09519 {P : Nat → Prop} (L : Laws P) : AtRow P 170169 248832 :=
  makeRow L 170169 248832
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨491198,0⟩ ⟨1414132,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09520 {P : Nat → Prop} (L : Laws P) : AtRow P 3417 248832 :=
  makeRow L 3417 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨12319,0⟩ ⟨851343,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09521 {P : Nat → Prop} (L : Laws P) : AtRow P 169305 248832 :=
  makeRow L 169305 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨343232,0⟩ ⟨1411215,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09522 {P : Nat → Prop} (L : Laws P) : AtRow P 96729 248832 :=
  makeRow L 96729 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨372283,0⟩ ⟨492021,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09523 {P : Nat → Prop} (L : Laws P) : AtRow P 34521 248832 :=
  makeRow L 34521 248832
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I]
    ⟨124420,0⟩ ⟨956319,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09524 {P : Nat → Prop} (L : Laws P) : AtRow P 2793 248832 :=
  makeRow L 2793 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨6806,0⟩ ⟨566159,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09525 {P : Nat → Prop} (L : Laws P) : AtRow P 127209 248832 :=
  makeRow L 127209 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨271688,0⟩ ⟨535419,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09526 {P : Nat → Prop} (L : Laws P) : AtRow P 85737 248832 :=
  makeRow L 85737 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨274672,0⟩ ⟨752783,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09527 {P : Nat → Prop} (L : Laws P) : AtRow P 210153 248832 :=
  makeRow L 210153 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨448835,0⟩ ⟨653517,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09528 {P : Nat → Prop} (L : Laws P) : AtRow P 81129 248832 :=
  makeRow L 81129 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨173273,0⟩ ⟨469809,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09529 {P : Nat → Prop} (L : Laws P) : AtRow P 205545 248832 :=
  makeRow L 205545 248832
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨493868,0⟩ ⟨681567,373248⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09530 {P : Nat → Prop} (L : Laws P) : AtRow P 27921 248832 :=
  makeRow L 27921 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨89452,0⟩ ⟨622697,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09531 {P : Nat → Prop} (L : Laws P) : AtRow P 152337 248832 :=
  makeRow L 152337 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨325355,0⟩ ⟨571197,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09532 {P : Nat → Prop} (L : Laws P) : AtRow P 110865 248832 :=
  makeRow L 110865 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨224758,0⟩ ⟨809321,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09533 {P : Nat → Prop} (L : Laws P) : AtRow P 235281 248832 :=
  makeRow L 235281 248832
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨502502,0⟩ ⟨689295,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09534 {P : Nat → Prop} (L : Laws P) : AtRow P 32907 248832 :=
  makeRow L 32907 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨118603,0⟩ ⟨1069731,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09535 {P : Nat → Prop} (L : Laws P) : AtRow P 157323 248832 :=
  makeRow L 157323 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨425255,0⟩ ⟨1542123,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09536 {P : Nat → Prop} (L : Laws P) : AtRow P 23691 248832 :=
  makeRow L 23691 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨85388,0⟩ ⟨1034739,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09537 {P : Nat → Prop} (L : Laws P) : AtRow P 148107 248832 :=
  makeRow L 148107 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨474481,0⟩ ⟨1507131,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09538 {P : Nat → Prop} (L : Laws P) : AtRow P 106635 248832 :=
  makeRow L 106635 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨243205,0⟩ ⟨1349667,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09539 {P : Nat → Prop} (L : Laws P) : AtRow P 231051 248832 :=
  makeRow L 231051 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨832727,0⟩ ⟨1822059,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09540 {P : Nat → Prop} (L : Laws P) : AtRow P 170427 248832 :=
  makeRow L 170427 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨614234,0⟩ ⟨1061252,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09541 {P : Nat → Prop} (L : Laws P) : AtRow P 14907 248832 :=
  makeRow L 14907 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨38251,0⟩ ⟨667592,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09542 {P : Nat → Prop} (L : Laws P) : AtRow P 70203 248832 :=
  makeRow L 70203 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨185078,0⟩ ⟨807560,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09543 {P : Nat → Prop} (L : Laws P) : AtRow P 225723 248832 :=
  makeRow L 225723 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨782750,0⟩ ⟨1201220,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09544 {P : Nat → Prop} (L : Laws P) : AtRow P 147963 248832 :=
  makeRow L 147963 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨316013,0⟩ ⟨847454,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09545 {P : Nat → Prop} (L : Laws P) : AtRow P 92667 248832 :=
  makeRow L 92667 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨197915,0⟩ ⟨729356,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09546 {P : Nat → Prop} (L : Laws P) : AtRow P 217083 248832 :=
  makeRow L 217083 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨440092,0⟩ ⟨1769025,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09547 {P : Nat → Prop} (L : Laws P) : AtRow P 32763 248832 :=
  makeRow L 32763 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨99634,0⟩ ⟨633591,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09548 {P : Nat → Prop} (L : Laws P) : AtRow P 157179 248832 :=
  makeRow L 157179 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨335696,0⟩ ⟨867137,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09549 {P : Nat → Prop} (L : Laws P) : AtRow P 74235 248832 :=
  makeRow L 74235 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨158549,0⟩ ⟨689990,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09550 {P : Nat → Prop} (L : Laws P) : AtRow P 198651 248832 :=
  makeRow L 198651 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨459248,0⟩ ⟨1006839,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09551 {P : Nat → Prop} (L : Laws P) : AtRow P 5115 248832 :=
  makeRow L 5115 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨16390,0⟩ ⟨571383,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09552 {P : Nat → Prop} (L : Laws P) : AtRow P 129531 248832 :=
  makeRow L 129531 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨276647,0⟩ ⟨808088,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09553 {P : Nat → Prop} (L : Laws P) : AtRow P 46587 248832 :=
  makeRow L 46587 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨99500,0⟩ ⟨630941,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09554 {P : Nat → Prop} (L : Laws P) : AtRow P 171003 248832 :=
  makeRow L 171003 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨547831,0⟩ ⟨944631,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09555 {P : Nat → Prop} (L : Laws P) : AtRow P 101883 248832 :=
  makeRow L 101883 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨217598,0⟩ ⟨749039,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09556 {P : Nat → Prop} (L : Laws P) : AtRow P 226299 248832 :=
  makeRow L 226299 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨724978,0⟩ ⟨1069047,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09557 {P : Nat → Prop} (L : Laws P) : AtRow P 3387 248832 :=
  makeRow L 3387 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨10049,0⟩ ⟨957647,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09558 {P : Nat → Prop} (L : Laws P) : AtRow P 127803 248832 :=
  makeRow L 127803 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨311266,0⟩ ⟨1430039,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09559 {P : Nat → Prop} (L : Laws P) : AtRow P 93627 248832 :=
  makeRow L 93627 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨299948,0⟩ ⟨866852,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09560 {P : Nat → Prop} (L : Laws P) : AtRow P 218043 248832 :=
  makeRow L 218043 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨785845,0⟩ ⟨1050471,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09561 {P : Nat → Prop} (L : Laws P) : AtRow P 84987 248832 :=
  makeRow L 84987 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨272269,0⟩ ⟨751095,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09562 {P : Nat → Prop} (L : Laws P) : AtRow P 209403 248832 :=
  makeRow L 209403 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨447233,0⟩ ⟨978674,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09563 {P : Nat → Prop} (L : Laws P) : AtRow P 181755 248832 :=
  makeRow L 181755 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨388184,0⟩ ⟨919625,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09564 {P : Nat → Prop} (L : Laws P) : AtRow P 98811 248832 :=
  makeRow L 98811 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨211037,0⟩ ⟨742478,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09565 {P : Nat → Prop} (L : Laws P) : AtRow P 84411 248832 :=
  makeRow L 84411 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨208391,0⟩ ⟨843524,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09566 {P : Nat → Prop} (L : Laws P) : AtRow P 34299 248832 :=
  makeRow L 34299 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨73256,0⟩ ⟨604697,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09567 {P : Nat → Prop} (L : Laws P) : AtRow P 75771 248832 :=
  makeRow L 75771 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨273088,0⟩ ⟨730359,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09568 {P : Nat → Prop} (L : Laws P) : AtRow P 200187 248832 :=
  makeRow L 200187 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨427550,0⟩ ⟨958991,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09569 {P : Nat → Prop} (L : Laws P) : AtRow P 6651 248832 :=
  makeRow L 6651 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨14207,0⟩ ⟨545648,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09570 {P : Nat → Prop} (L : Laws P) : AtRow P 89595 248832 :=
  makeRow L 89595 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨191354,0⟩ ⟨722795,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09571 {P : Nat → Prop} (L : Laws P) : AtRow P 214011 248832 :=
  makeRow L 214011 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨685612,0⟩ ⟨1041399,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09572 {P : Nat → Prop} (L : Laws P) : AtRow P 20475 248832 :=
  makeRow L 20475 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨62267,0⟩ ⟨605943,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09573 {P : Nat → Prop} (L : Laws P) : AtRow P 144891 248832 :=
  makeRow L 144891 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨309452,0⟩ ⟨840893,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09574 {P : Nat → Prop} (L : Laws P) : AtRow P 65547 248832 :=
  makeRow L 65547 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨172804,0⟩ ⟨1193662,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09575 {P : Nat → Prop} (L : Laws P) : AtRow P 189963 248832 :=
  makeRow L 189963 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨385112,0⟩ ⟨1666054,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09576 {P : Nat → Prop} (L : Laws P) : AtRow P 13707 248832 :=
  makeRow L 13707 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨44515,0⟩ ⟨996832,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09577 {P : Nat → Prop} (L : Laws P) : AtRow P 138123 248832 :=
  makeRow L 138123 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨420026,0⟩ ⟨1469224,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09578 {P : Nat → Prop} (L : Laws P) : AtRow P 96651 248832 :=
  makeRow L 96651 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨297923,0⟩ ⟨1311760,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09579 {P : Nat → Prop} (L : Laws P) : AtRow P 221067 248832 :=
  makeRow L 221067 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨796744,0⟩ ⟨1784152,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09580 {P : Nat → Prop} (L : Laws P) : AtRow P 51723 248832 :=
  makeRow L 51723 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨165704,0⟩ ⟨1141174,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09581 {P : Nat → Prop} (L : Laws P) : AtRow P 176139 248832 :=
  makeRow L 176139 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨643483,0⟩ ⟨1613566,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09582 {P : Nat → Prop} (L : Laws P) : AtRow P 20619 248832 :=
  makeRow L 20619 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨41803,0⟩ ⟨1023076,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09583 {P : Nat → Prop} (L : Laws P) : AtRow P 145035 248832 :=
  makeRow L 145035 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    ⟨529852,0⟩ ⟨1495468,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09584 {P : Nat → Prop} (L : Laws P) : AtRow P 77307 248832 :=
  makeRow L 77307 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨165110,0⟩ ⟨696551,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09585 {P : Nat → Prop} (L : Laws P) : AtRow P 145851 248832 :=
  makeRow L 145851 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨332645,0⟩ ⟨999044,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09586 {P : Nat → Prop} (L : Laws P) : AtRow P 239163 248832 :=
  makeRow L 239163 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨545461,0⟩ ⟨1235240,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09587 {P : Nat → Prop} (L : Laws P) : AtRow P 7611 248832 :=
  makeRow L 7611 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨24386,0⟩ ⟨649124,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09588 {P : Nat → Prop} (L : Laws P) : AtRow P 90555 248832 :=
  makeRow L 90555 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨217580,0⟩ ⟨859076,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09589 {P : Nat → Prop} (L : Laws P) : AtRow P 183867 248832 :=
  makeRow L 183867 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨559130,0⟩ ⟨1095272,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09590 {P : Nat → Prop} (L : Laws P) : AtRow P 100923 248832 :=
  makeRow L 100923 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨204602,0⟩ ⟨885320,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09591 {P : Nat → Prop} (L : Laws P) : AtRow P 12795 248832 :=
  makeRow L 12795 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨27329,0⟩ ⟨558770,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09592 {P : Nat → Prop} (L : Laws P) : AtRow P 137211 248832 :=
  makeRow L 137211 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨329681,0⟩ ⟨868599,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09593 {P : Nat → Prop} (L : Laws P) : AtRow P 54267 248832 :=
  makeRow L 54267 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨173854,0⟩ ⟨681975,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09594 {P : Nat → Prop} (L : Laws P) : AtRow P 178683 248832 :=
  makeRow L 178683 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨381623,0⟩ ⟨913064,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09595 {P : Nat → Prop} (L : Laws P) : AtRow P 95739 248832 :=
  makeRow L 95739 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨204476,0⟩ ⟨735917,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09596 {P : Nat → Prop} (L : Laws P) : AtRow P 220155 248832 :=
  makeRow L 220155 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨705295,0⟩ ⟨1055223,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09597 {P : Nat → Prop} (L : Laws P) : AtRow P 68091 248832 :=
  makeRow L 68091 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨145427,0⟩ ⟨676868,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09598 {P : Nat → Prop} (L : Laws P) : AtRow P 192507 248832 :=
  makeRow L 192507 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨693812,0⟩ ⟨993015,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09599 {P : Nat → Prop} (L : Laws P) : AtRow P 150027 248832 :=
  makeRow L 150027 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨480632,0⟩ ⟨504807,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09600 {P : Nat → Prop} (L : Laws P) : AtRow P 67083 248832 :=
  makeRow L 67083 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨206782,0⟩ ⟨399831,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09601 {P : Nat → Prop} (L : Laws P) : AtRow P 2607 248832 :=
  makeRow L 2607 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨5570,0⟩ ⟨537011,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09602 {P : Nat → Prop} (L : Laws P) : AtRow P 127023 248832 :=
  makeRow L 127023 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨406936,0⟩ ⟨713539,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09603 {P : Nat → Prop} (L : Laws P) : AtRow P 213423 248832 :=
  makeRow L 213423 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨683728,0⟩ ⟨658173,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09604 {P : Nat → Prop} (L : Laws P) : AtRow P 16431 248832 :=
  makeRow L 16431 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨52642,0⟩ ⟨503587,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09605 {P : Nat → Prop} (L : Laws P) : AtRow P 140847 248832 :=
  makeRow L 140847 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨300815,0⟩ ⟨832256,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09606 {P : Nat → Prop} (L : Laws P) : AtRow P 37167 248832 :=
  makeRow L 37167 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨119072,0⟩ ⟨542953,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09607 {P : Nat → Prop} (L : Laws P) : AtRow P 161583 248832 :=
  makeRow L 161583 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨552787,0⟩ ⟨779149,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09608 {P : Nat → Prop} (L : Laws P) : AtRow P 120111 248832 :=
  makeRow L 120111 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨432892,0⟩ ⟨700417,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09609 {P : Nat → Prop} (L : Laws P) : AtRow P 244527 248832 :=
  makeRow L 244527 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨587530,0⟩ ⟨936613,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09610 {P : Nat → Prop} (L : Laws P) : AtRow P 1455 248832 :=
  makeRow L 1455 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨5248,0⟩ ⟨950311,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09611 {P : Nat → Prop} (L : Laws P) : AtRow P 105135 248832 :=
  makeRow L 105135 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨324074,0⟩ ⟨1007979,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09612 {P : Nat → Prop} (L : Laws P) : AtRow P 229551 248832 :=
  makeRow L 229551 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨883472,0⟩ ⟨1816363,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09613 {P : Nat → Prop} (L : Laws P) : AtRow P 11823 248832 :=
  makeRow L 11823 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨25253,0⟩ ⟨556694,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09614 {P : Nat → Prop} (L : Laws P) : AtRow P 136239 248832 :=
  makeRow L 136239 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨368264,0⟩ ⟨1026859,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09615 {P : Nat → Prop} (L : Laws P) : AtRow P 94767 248832 :=
  makeRow L 94767 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨202400,0⟩ ⟨733841,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09616 {P : Nat → Prop} (L : Laws P) : AtRow P 219183 248832 :=
  makeRow L 219183 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨702181,0⟩ ⟨1248043,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09617 {P : Nat → Prop} (L : Laws P) : AtRow P 32559 248832 :=
  makeRow L 32559 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨74260,0⟩ ⟨534205,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09618 {P : Nat → Prop} (L : Laws P) : AtRow P 156975 248832 :=
  makeRow L 156975 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨377168,0⟩ ⟨770401,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09619 {P : Nat → Prop} (L : Laws P) : AtRow P 132783 248832 :=
  makeRow L 132783 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨358922,0⟩ ⟨1086711,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09620 {P : Nat → Prop} (L : Laws P) : AtRow P 29103 248832 :=
  makeRow L 29103 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨93238,0⟩ ⟨395733,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09621 {P : Nat → Prop} (L : Laws P) : AtRow P 153519 248832 :=
  makeRow L 153519 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨466844,0⟩ ⟨1430585,884736⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09622 {P : Nat → Prop} (L : Laws P) : AtRow P 70575 248832 :=
  makeRow L 70575 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨143078,0⟩ ⟨539001,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09623 {P : Nat → Prop} (L : Laws P) : AtRow P 122415 248832 :=
  makeRow L 122415 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨261449,0⟩ ⟨792890,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09624 {P : Nat → Prop} (L : Laws P) : AtRow P 159 248832 :=
  makeRow L 159 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨365,0⟩ ⟨945391,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09625 {P : Nat → Prop} (L : Laws P) : AtRow P 86559 248832 :=
  makeRow L 86559 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨311968,0⟩ ⟨1006175,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09626 {P : Nat → Prop} (L : Laws P) : AtRow P 210975 248832 :=
  makeRow L 210975 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨487738,0⟩ ⟨982031,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09627 {P : Nat → Prop} (L : Laws P) : AtRow P 55455 248832 :=
  makeRow L 55455 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨168638,0⟩ ⟨1155343,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09628 {P : Nat → Prop} (L : Laws P) : AtRow P 221343 248832 :=
  makeRow L 221343 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨851882,0⟩ ⟨1785199,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09629 {P : Nat → Prop} (L : Laws P) : AtRow P 69279 248832 :=
  makeRow L 69279 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨142367,0⟩ ⟨636224,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09630 {P : Nat → Prop} (L : Laws P) : AtRow P 193695 248832 :=
  makeRow L 193695 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨698093,0⟩ ⟨885056,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09631 {P : Nat → Prop} (L : Laws P) : AtRow P 141855 248832 :=
  makeRow L 141855 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨409469,0⟩ ⟨1172063,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09632 {P : Nat → Prop} (L : Laws P) : AtRow P 81663 248832 :=
  makeRow L 81663 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨186251,0⟩ ⟨991487,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09633 {P : Nat → Prop} (L : Laws P) : AtRow P 206079 248832 :=
  makeRow L 206079 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨669208,0⟩ ⟨1364735,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09634 {P : Nat → Prop} (L : Laws P) : AtRow P 1311 248832 :=
  makeRow L 1311 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨2660,0⟩ ⟨949765,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09635 {P : Nat → Prop} (L : Laws P) : AtRow P 125727 248832 :=
  makeRow L 125727 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨331454,0⟩ ⟨1422157,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09636 {P : Nat → Prop} (L : Laws P) : AtRow P 15135 248832 :=
  makeRow L 15135 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨38836,0⟩ ⟨791903,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09637 {P : Nat → Prop} (L : Laws P) : AtRow P 139551 248832 :=
  makeRow L 139551 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨335303,0⟩ ⟨1165151,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09638 {P : Nat → Prop} (L : Laws P) : AtRow P 98079 248832 :=
  makeRow L 98079 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨223691,0⟩ ⟨1170827,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09639 {P : Nat → Prop} (L : Laws P) : AtRow P 160287 248832 :=
  makeRow L 160287 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨324950,0⟩ ⟨1227359,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09640 {P : Nat → Prop} (L : Laws P) : AtRow P 231 248832 :=
  makeRow L 231 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨637,0⟩ ⟨840591,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09641 {P : Nat → Prop} (L : Laws P) : AtRow P 124647 248832 :=
  makeRow L 124647 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨266216,0⟩ ⟨797657,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09642 {P : Nat → Prop} (L : Laws P) : AtRow P 14055 248832 :=
  makeRow L 14055 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨30020,0⟩ ⟨561461,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09643 {P : Nat → Prop} (L : Laws P) : AtRow P 179943 248832 :=
  makeRow L 179943 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨384314,0⟩ ⟨915755,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09644 {P : Nat → Prop} (L : Laws P) : AtRow P 96999 248832 :=
  makeRow L 96999 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨207167,0⟩ ⟨738608,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09645 {P : Nat → Prop} (L : Laws P) : AtRow P 152295 248832 :=
  makeRow L 152295 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨325265,0⟩ ⟨856706,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09646 {P : Nat → Prop} (L : Laws P) : AtRow P 69351 248832 :=
  makeRow L 69351 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨148118,0⟩ ⟨679559,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09647 {P : Nat → Prop} (L : Laws P) : AtRow P 110823 248832 :=
  makeRow L 110823 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨337009,0⟩ ⟨910379,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09648 {P : Nat → Prop} (L : Laws P) : AtRow P 235239 248832 :=
  makeRow L 235239 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨502412,0⟩ ⟨1225307,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09649 {P : Nat → Prop} (L : Laws P) : AtRow P 77991 248832 :=
  makeRow L 77991 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨237169,0⟩ ⟨1240910,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09650 {P : Nat → Prop} (L : Laws P) : AtRow P 202407 248832 :=
  makeRow L 202407 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨648437,0⟩ ⟨601653,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09651 {P : Nat → Prop} (L : Laws P) : AtRow P 141063 248832 :=
  makeRow L 141063 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨338936,0⟩ ⟨740193,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09652 {P : Nat → Prop} (L : Laws P) : AtRow P 58119 248832 :=
  makeRow L 58119 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨167765,0⟩ ⟨582729,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09653 {P : Nat → Prop} (L : Laws P) : AtRow P 30471 248832 :=
  makeRow L 30471 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨89159,0⟩ ⟨530241,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09654 {P : Nat → Prop} (L : Laws P) : AtRow P 154887 248832 :=
  makeRow L 154887 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨418670,0⟩ ⟨1149656,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09655 {P : Nat → Prop} (L : Laws P) : AtRow P 113415 248832 :=
  makeRow L 113415 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨368299,0⟩ ⟨687705,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09656 {P : Nat → Prop} (L : Laws P) : AtRow P 143079 248832 :=
  makeRow L 143079 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨305582,0⟩ ⟨837023,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09657 {P : Nat → Prop} (L : Laws P) : AtRow P 60135 248832 :=
  makeRow L 60135 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨128435,0⟩ ⟨659876,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09658 {P : Nat → Prop} (L : Laws P) : AtRow P 65319 248832 :=
  makeRow L 65319 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨198634,0⟩ ⟨1192796,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09659 {P : Nat → Prop} (L : Laws P) : AtRow P 231207 248832 :=
  makeRow L 231207 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨468725,0⟩ ⟨1822652,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09660 {P : Nat → Prop} (L : Laws P) : AtRow P 173607 248832 :=
  makeRow L 173607 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨501121,0⟩ ⟨1202963,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09661 {P : Nat → Prop} (L : Laws P) : AtRow P 28455 248832 :=
  makeRow L 28455 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨77968,0⟩ ⟨1052828,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09662 {P : Nat → Prop} (L : Laws P) : AtRow P 194343 248832 :=
  makeRow L 194343 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨590987,0⟩ ⟨1682684,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09663 {P : Nat → Prop} (L : Laws P) : AtRow P 111399 248832 :=
  makeRow L 111399 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨434593,0⟩ ⟨1367756,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09664 {P : Nat → Prop} (L : Laws P) : AtRow P 142503 248832 :=
  makeRow L 142503 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨462757,0⟩ ⟨1485854,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09665 {P : Nat → Prop} (L : Laws P) : AtRow P 59559 248832 :=
  makeRow L 59559 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨160994,0⟩ ⟨1170926,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09666 {P : Nat → Prop} (L : Laws P) : AtRow P 225447 248832 :=
  makeRow L 225447 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨457048,0⟩ ⟨1800782,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09667 {P : Nat → Prop} (L : Laws P) : AtRow P 23271 248832 :=
  makeRow L 23271 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨49703,0⟩ ⟨581144,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09668 {P : Nat → Prop} (L : Laws P) : AtRow P 189159 248832 :=
  makeRow L 189159 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨403997,0⟩ ⟨935438,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09669 {P : Nat → Prop} (L : Laws P) : AtRow P 106215 248832 :=
  makeRow L 106215 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨226850,0⟩ ⟨758291,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09670 {P : Nat → Prop} (L : Laws P) : AtRow P 133863 248832 :=
  makeRow L 133863 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨285899,0⟩ ⟨817340,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09671 {P : Nat → Prop} (L : Laws P) : AtRow P 216807 248832 :=
  makeRow L 216807 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨463046,0⟩ ⟨994487,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09672 {P : Nat → Prop} (L : Laws P) : AtRow P 22407 248832 :=
  makeRow L 22407 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨70015,0⟩ ⟨386199,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09673 {P : Nat → Prop} (L : Laws P) : AtRow P 132999 248832 :=
  makeRow L 132999 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨479341,0⟩ ⟨543663,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09674 {P : Nat → Prop} (L : Laws P) : AtRow P 215943 248832 :=
  makeRow L 215943 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨518851,0⟩ ⟨661761,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09675 {P : Nat → Prop} (L : Laws P) : AtRow P 57063 248832 :=
  makeRow L 57063 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨121874,0⟩ ⟨653315,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09676 {P : Nat → Prop} (L : Laws P) : AtRow P 222951 248832 :=
  makeRow L 222951 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨476168,0⟩ ⟨1007609,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09677 {P : Nat → Prop} (L : Laws P) : AtRow P 243687 248832 :=
  makeRow L 243687 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨771787,0⟩ ⟨1402527,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09678 {P : Nat → Prop} (L : Laws P) : AtRow P 8679 248832 :=
  makeRow L 8679 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨19049,0⟩ ⟨733305,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09679 {P : Nat → Prop} (L : Laws P) : AtRow P 133095 248832 :=
  makeRow L 133095 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨479687,0⟩ ⟨1087599,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09680 {P : Nat → Prop} (L : Laws P) : AtRow P 29415 248832 :=
  makeRow L 29415 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨62825,0⟩ ⟨594266,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09681 {P : Nat → Prop} (L : Laws P) : AtRow P 70887 248832 :=
  makeRow L 70887 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨227098,0⟩ ⟨757855,589824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09682 {P : Nat → Prop} (L : Laws P) : AtRow P 195303 248832 :=
  makeRow L 195303 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨417119,0⟩ ⟨948560,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09683 {P : Nat → Prop} (L : Laws P) : AtRow P 83847 248832 :=
  makeRow L 83847 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨302194,0⟩ ⟨473679,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09684 {P : Nat → Prop} (L : Laws P) : AtRow P 32007 248832 :=
  makeRow L 32007 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨82126,0⟩ ⟨533157,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09685 {P : Nat → Prop} (L : Laws P) : AtRow P 156423 248832 :=
  makeRow L 156423 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨422822,0⟩ ⟨769353,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09686 {P : Nat → Prop} (L : Laws P) : AtRow P 111495 248832 :=
  makeRow L 111495 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨381434,0⟩ ⟨513045,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09687 {P : Nat → Prop} (L : Laws P) : AtRow P 18183 248832 :=
  makeRow L 18183 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨43691,0⟩ ⟨506913,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09688 {P : Nat → Prop} (L : Laws P) : AtRow P 142599 248832 :=
  makeRow L 142599 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨501244,0⟩ ⟨743109,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09689 {P : Nat → Prop} (L : Laws P) : AtRow P 59655 248832 :=
  makeRow L 59655 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨120940,0⟩ ⟨585645,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09690 {P : Nat → Prop} (L : Laws P) : AtRow P 184071 248832 :=
  makeRow L 184071 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨553373,0⟩ ⟨821841,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09691 {P : Nat → Prop} (L : Laws P) : AtRow P 19335 248832 :=
  makeRow L 19335 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨46459,0⟩ ⟨381825,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09692 {P : Nat → Prop} (L : Laws P) : AtRow P 185223 248832 :=
  makeRow L 185223 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨685900,0⟩ ⟨618021,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09693 {P : Nat → Prop} (L : Laws P) : AtRow P 135975 248832 :=
  makeRow L 135975 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨523328,0⟩ ⟨1461068,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09694 {P : Nat → Prop} (L : Laws P) : AtRow P 73767 248832 :=
  makeRow L 73767 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨149549,0⟩ ⟨1224872,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09695 {P : Nat → Prop} (L : Laws P) : AtRow P 198183 248832 :=
  makeRow L 198183 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨627670,0⟩ ⟨1697264,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09696 {P : Nat → Prop} (L : Laws P) : AtRow P 25383 248832 :=
  makeRow L 25383 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨86840,0⟩ ⟨1041164,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09697 {P : Nat → Prop} (L : Laws P) : AtRow P 158439 248832 :=
  makeRow L 158439 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨338387,0⟩ ⟨869828,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09698 {P : Nat → Prop} (L : Laws P) : AtRow P 241383 248832 :=
  makeRow L 241383 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨515534,0⟩ ⟨1046975,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09699 {P : Nat → Prop} (L : Laws P) : AtRow P 103143 248832 :=
  makeRow L 103143 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨220289,0⟩ ⟨751730,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09700 {P : Nat → Prop} (L : Laws P) : AtRow P 10983 248832 :=
  makeRow L 10983 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨23459,0⟩ ⟨554900,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09701 {P : Nat → Prop} (L : Laws P) : AtRow P 176871 248832 :=
  makeRow L 176871 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨377753,0⟩ ⟨909194,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09702 {P : Nat → Prop} (L : Laws P) : AtRow P 182055 248832 :=
  makeRow L 182055 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨394130,0⟩ ⟨1636028,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09703 {P : Nat → Prop} (L : Laws P) : AtRow P 99111 248832 :=
  makeRow L 99111 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨301393,0⟩ ⟨1321100,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09704 {P : Nat → Prop} (L : Laws P) : AtRow P 13575 248832 :=
  makeRow L 13575 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨48929,0⟩ ⟨498165,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09705 {P : Nat → Prop} (L : Laws P) : AtRow P 137991 248832 :=
  makeRow L 137991 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨472078,0⟩ ⟨734361,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09706 {P : Nat → Prop} (L : Laws P) : AtRow P 22575 248832 :=
  makeRow L 22575 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨72325,0⟩ ⟨515251,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09707 {P : Nat → Prop} (L : Laws P) : AtRow P 146991 248832 :=
  makeRow L 146991 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨313937,0⟩ ⟨845378,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09708 {P : Nat → Prop} (L : Laws P) : AtRow P 64047 248832 :=
  makeRow L 64047 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨136790,0⟩ ⟨668231,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09709 {P : Nat → Prop} (L : Laws P) : AtRow P 188463 248832 :=
  makeRow L 188463 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨603766,0⟩ ⟨830179,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09710 {P : Nat → Prop} (L : Laws P) : AtRow P 53679 248832 :=
  makeRow L 53679 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨171970,0⟩ ⟨1148599,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09711 {P : Nat → Prop} (L : Laws P) : AtRow P 108975 248832 :=
  makeRow L 108975 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨349117,0⟩ ⟨1358551,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09712 {P : Nat → Prop} (L : Laws P) : AtRow P 233391 248832 :=
  makeRow L 233391 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨709729,0⟩ ⟨813753,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09713 {P : Nat → Prop} (L : Laws P) : AtRow P 77871 248832 :=
  makeRow L 77871 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨249472,0⟩ ⟨620227,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09714 {P : Nat → Prop} (L : Laws P) : AtRow P 202287 248832 :=
  makeRow L 202287 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨432035,0⟩ ⟨963476,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09715 {P : Nat → Prop} (L : Laws P) : AtRow P 119343 248832 :=
  makeRow L 119343 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨254888,0⟩ ⟨786329,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09716 {P : Nat → Prop} (L : Laws P) : AtRow P 243759 248832 :=
  makeRow L 243759 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨780913,0⟩ ⟨935155,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09717 {P : Nat → Prop} (L : Laws P) : AtRow P 89391 248832 :=
  makeRow L 89391 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨322175,0⟩ ⟨642097,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09718 {P : Nat → Prop} (L : Laws P) : AtRow P 213807 248832 :=
  makeRow L 213807 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨659047,0⟩ ⟨878293,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09719 {P : Nat → Prop} (L : Laws P) : AtRow P 27183 248832 :=
  makeRow L 27183 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨58058,0⟩ ⟨589499,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09720 {P : Nat → Prop} (L : Laws P) : AtRow P 151599 248832 :=
  makeRow L 151599 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨485668,0⟩ ⟨760195,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09721 {P : Nat → Prop} (L : Laws P) : AtRow P 110127 248832 :=
  makeRow L 110127 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨235205,0⟩ ⟨1211489,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09722 {P : Nat → Prop} (L : Laws P) : AtRow P 234543 248832 :=
  makeRow L 234543 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨713233,0⟩ ⟨1631393,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09723 {P : Nat → Prop} (L : Laws P) : AtRow P 42159 248832 :=
  makeRow L 42159 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I]
    ⟨128206,0⟩ ⟨1104859,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09724 {P : Nat → Prop} (L : Laws P) : AtRow P 166575 248832 :=
  makeRow L 166575 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨641098,0⟩ ⟨1182939,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09725 {P : Nat → Prop} (L : Laws P) : AtRow P 104367 248832 :=
  makeRow L 104367 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨282112,0⟩ ⟨596025,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09726 {P : Nat → Prop} (L : Laws P) : AtRow P 31791 248832 :=
  makeRow L 31791 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨114581,0⟩ ⟨532747,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09727 {P : Nat → Prop} (L : Laws P) : AtRow P 156207 248832 :=
  makeRow L 156207 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨333620,0⟩ ⟨865061,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09728 {P : Nat → Prop} (L : Laws P) : AtRow P 73263 248832 :=
  makeRow L 73263 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨156473,0⟩ ⟨687914,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09729 {P : Nat → Prop} (L : Laws P) : AtRow P 197679 248832 :=
  makeRow L 197679 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨474968,0⟩ ⟨753489,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09730 {P : Nat → Prop} (L : Laws P) : AtRow P 49071 248832 :=
  makeRow L 49071 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I]
    ⟨167878,0⟩ ⟨1131103,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09731 {P : Nat → Prop} (L : Laws P) : AtRow P 173487 248832 :=
  makeRow L 173487 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨468947,0⟩ ⟨1603495,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09732 {P : Nat → Prop} (L : Laws P) : AtRow P 90543 248832 :=
  makeRow L 90543 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨290068,0⟩ ⟨1288567,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09733 {P : Nat → Prop} (L : Laws P) : AtRow P 59439 248832 :=
  makeRow L 59439 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨190423,0⟩ ⟨822059,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09734 {P : Nat → Prop} (L : Laws P) : AtRow P 183855 248832 :=
  makeRow L 183855 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨392669,0⟩ ⟨924110,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09735 {P : Nat → Prop} (L : Laws P) : AtRow P 100911 248832 :=
  makeRow L 100911 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨215522,0⟩ ⟨746963,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09736 {P : Nat → Prop} (L : Laws P) : AtRow P 225327 248832 :=
  makeRow L 225327 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨721864,0⟩ ⟨1264427,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09737 {P : Nat → Prop} (L : Laws P) : AtRow P 145407 248832 :=
  makeRow L 145407 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨511114,0⟩ ⟨1330559,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09738 {P : Nat → Prop} (L : Laws P) : AtRow P 55551 248832 :=
  makeRow L 55551 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨200213,0⟩ ⟨913151,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09739 {P : Nat → Prop} (L : Laws P) : AtRow P 221439 248832 :=
  makeRow L 221439 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨728899,0⟩ ⟨1410815,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09740 {P : Nat → Prop} (L : Laws P) : AtRow P 7167 248832 :=
  makeRow L 7167 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I]
    ⟨20180,0⟩ ⟨863999,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09741 {P : Nat → Prop} (L : Laws P) : AtRow P 131583 248832 :=
  makeRow L 131583 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I]
    ⟨513334,0⟩ ⟨1283903,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09742 {P : Nat → Prop} (L : Laws P) : AtRow P 85791 248832 :=
  makeRow L 85791 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨309200,0⟩ ⟨1270525,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09743 {P : Nat → Prop} (L : Laws P) : AtRow P 210207 248832 :=
  makeRow L 210207 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨485962,0⟩ ⟨1742917,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09744 {P : Nat → Prop} (L : Laws P) : AtRow P 78879 248832 :=
  makeRow L 78879 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H]
    ⟨252701,0⟩ ⟨699908,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09745 {P : Nat → Prop} (L : Laws P) : AtRow P 203295 248832 :=
  makeRow L 203295 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨678305,0⟩ ⟨858337,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09746 {P : Nat → Prop} (L : Laws P) : AtRow P 166431 248832 :=
  makeRow L 166431 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨513014,0⟩ ⟨553685,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09747 {P : Nat → Prop} (L : Laws P) : AtRow P 21279 248832 :=
  makeRow L 21279 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H]
    ⟨72800,0⟩ ⟨1025581,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09748 {P : Nat → Prop} (L : Laws P) : AtRow P 104223 248832 :=
  makeRow L 104223 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H]
    ⟨211292,0⟩ ⟨1340509,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09749 {P : Nat → Prop} (L : Laws P) : AtRow P 242463 248832 :=
  makeRow L 242463 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H]
    ⟨933166,0⟩ ⟨1865389,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09750 {P : Nat → Prop} (L : Laws P) : AtRow P 59583 248832 :=
  makeRow L 59583 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨120794,0⟩ ⟨1040903,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09751 {P : Nat → Prop} (L : Laws P) : AtRow P 183999 248832 :=
  makeRow L 183999 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨663148,0⟩ ⟨1460807,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09752 {P : Nat → Prop} (L : Laws P) : AtRow P 101055 248832 :=
  makeRow L 101055 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨345718,0⟩ ⟨1328480,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09753 {P : Nat → Prop} (L : Laws P) : AtRow P 108831 248832 :=
  makeRow L 108831 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨251600,0⟩ ⟨1018503,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09754 {P : Nat → Prop} (L : Laws P) : AtRow P 101151 248832 :=
  makeRow L 101151 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨369533,0⟩ ⟨1049951,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09755 {P : Nat → Prop} (L : Laws P) : AtRow P 225567 248832 :=
  makeRow L 225567 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨812962,0⟩ ⟨1423199,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09756 {P : Nat → Prop} (L : Laws P) : AtRow P 235647 248832 :=
  makeRow L 235647 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨680200,0⟩ ⟨1453439,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09757 {P : Nat → Prop} (L : Laws P) : AtRow P 55071 248832 :=
  makeRow L 55071 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨211955,0⟩ ⟨911711,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09758 {P : Nat → Prop} (L : Laws P) : AtRow P 179487 248832 :=
  makeRow L 179487 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨485165,0⟩ ⟨1219707,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09759 {P : Nat → Prop} (L : Laws P) : AtRow P 96543 248832 :=
  makeRow L 96543 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨347951,0⟩ ⟨874233,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09760 {P : Nat → Prop} (L : Laws P) : AtRow P 220959 248832 :=
  makeRow L 220959 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨717529,0⟩ ⟨1409375,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09761 {P : Nat → Prop} (L : Laws P) : AtRow P 72351 248832 :=
  makeRow L 72351 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨247520,0⟩ ⟨963551,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09762 {P : Nat → Prop} (L : Laws P) : AtRow P 196767 248832 :=
  makeRow L 196767 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨757297,0⟩ ⟨1691887,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09763 {P : Nat → Prop} (L : Laws P) : AtRow P 20511 248832 :=
  makeRow L 20511 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨73927,0⟩ ⟨575249,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09764 {P : Nat → Prop} (L : Laws P) : AtRow P 103455 248832 :=
  makeRow L 103455 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨331433,0⟩ ⟨752396,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09765 {P : Nat → Prop} (L : Laws P) : AtRow P 41247 248832 :=
  makeRow L 41247 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨99107,0⟩ ⟨734265,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09766 {P : Nat → Prop} (L : Laws P) : AtRow P 165663 248832 :=
  makeRow L 165663 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨453908,0⟩ ⟨1243487,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09767 {P : Nat → Prop} (L : Laws P) : AtRow P 82719 248832 :=
  makeRow L 82719 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨251546,0⟩ ⟨994655,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09768 {P : Nat → Prop} (L : Laws P) : AtRow P 207135 248832 :=
  makeRow L 207135 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨672638,0⟩ ⟨1154169,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09769 {P : Nat → Prop} (L : Laws P) : AtRow P 54567 248832 :=
  makeRow L 54567 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨199351,0⟩ ⟨404533,331776⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09770 {P : Nat → Prop} (L : Laws P) : AtRow P 178983 248832 :=
  makeRow L 178983 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨589150,0⟩ ⟨1624364,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09771 {P : Nat → Prop} (L : Laws P) : AtRow P 26343 248832 :=
  makeRow L 26343 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨56264,0⟩ ⟨550352,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09772 {P : Nat → Prop} (L : Laws P) : AtRow P 150759 248832 :=
  makeRow L 150759 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨482977,0⟩ ⟨799184,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09773 {P : Nat → Prop} (L : Laws P) : AtRow P 164583 248832 :=
  makeRow L 164583 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨351509,0⟩ ⟨882950,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09774 {P : Nat → Prop} (L : Laws P) : AtRow P 93159 248832 :=
  makeRow L 93159 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.I,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨335755,0⟩ ⟨1154223,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09775 {P : Nat → Prop} (L : Laws P) : AtRow P 155367 248832 :=
  makeRow L 155367 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨331826,0⟩ ⟨863267,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09776 {P : Nat → Prop} (L : Laws P) : AtRow P 82975 248832 :=
  makeRow L 82975 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨265823,0⟩ ⟨472437,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09777 {P : Nat → Prop} (L : Laws P) : AtRow P 221215 248832 :=
  makeRow L 221215 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨531518,0⟩ ⟨669267,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09778 {P : Nat → Prop} (L : Laws P) : AtRow P 159007 248832 :=
  makeRow L 159007 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨322355,0⟩ ⟨1161387,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09779 {P : Nat → Prop} (L : Laws P) : AtRow P 31999 248832 :=
  makeRow L 31999 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨123158,0⟩ ⟨842495,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09780 {P : Nat → Prop} (L : Laws P) : AtRow P 114943 248832 :=
  makeRow L 114943 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨349537,0⟩ ⟨1091327,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09781 {P : Nat → Prop} (L : Laws P) : AtRow P 169663 248832 :=
  makeRow L 169663 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨580429,0⟩ ⟨1191731,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09782 {P : Nat → Prop} (L : Laws P) : AtRow P 133375 248832 :=
  makeRow L 133375 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨411122,0⟩ ⟨1146623,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09783 {P : Nat → Prop} (L : Laws P) : AtRow P 50431 248832 :=
  makeRow L 50431 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨129398,0⟩ ⟨897791,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09784 {P : Nat → Prop} (L : Laws P) : AtRow P 123007 248832 :=
  makeRow L 123007 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H]
    [.D,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨374059,0⟩ ⟨743679,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09785 {P : Nat → Prop} (L : Laws P) : AtRow P 84127 248832 :=
  makeRow L 84127 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨259319,0⟩ ⟨1264207,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09786 {P : Nat → Prop} (L : Laws P) : AtRow P 208543 248832 :=
  makeRow L 208543 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨634168,0⟩ ⟨1372127,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09787 {P : Nat → Prop} (L : Laws P) : AtRow P 135967 248832 :=
  makeRow L 135967 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨310102,0⟩ ⟨974025,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09788 {P : Nat → Prop} (L : Laws P) : AtRow P 218911 248832 :=
  makeRow L 218911 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨842522,0⟩ ⟨1183977,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09789 {P : Nat → Prop} (L : Laws P) : AtRow P 73759 248832 :=
  makeRow L 73759 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨177224,0⟩ ⟨459315,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09790 {P : Nat → Prop} (L : Laws P) : AtRow P 18463 248832 :=
  makeRow L 18463 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨48022,0⟩ ⟨380583,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09791 {P : Nat → Prop} (L : Laws P) : AtRow P 39199 248832 :=
  makeRow L 39199 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨103343,0⟩ ⟨820215,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09792 {P : Nat → Prop} (L : Laws P) : AtRow P 160303 248832 :=
  makeRow L 160303 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨342368,0⟩ ⟨873809,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09793 {P : Nat → Prop} (L : Laws P) : AtRow P 159727 248832 :=
  makeRow L 159727 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨485722,0⟩ ⟨689445,419904⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09794 {P : Nat → Prop} (L : Laws P) : AtRow P 90607 248832 :=
  makeRow L 90607 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨290273,0⟩ ⟨966607,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09795 {P : Nat → Prop} (L : Laws P) : AtRow P 75055 248832 :=
  makeRow L 75055 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨180338,0⟩ ⟨728747,559872⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09796 {P : Nat → Prop} (L : Laws P) : AtRow P 199471 248832 :=
  makeRow L 199471 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨539183,0⟩ ⟨1276615,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09797 {P : Nat → Prop} (L : Laws P) : AtRow P 144175 248832 :=
  makeRow L 144175 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨519620,0⟩ ⟨1119151,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09798 {P : Nat → Prop} (L : Laws P) : AtRow P 81967 248832 :=
  makeRow L 81967 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨262594,0⟩ ⟨628003,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09799 {P : Nat → Prop} (L : Laws P) : AtRow P 206383 248832 :=
  makeRow L 206383 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨440783,0⟩ ⟨972224,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09800 {P : Nat → Prop} (L : Laws P) : AtRow P 24295 248832 :=
  makeRow L 24295 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨51890,0⟩ ⟨583331,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09801 {P : Nat → Prop} (L : Laws P) : AtRow P 107239 248832 :=
  makeRow L 107239 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨229037,0⟩ ⟨760478,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09802 {P : Nat → Prop} (L : Laws P) : AtRow P 28327 248832 :=
  makeRow L 28327 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨90752,0⟩ ⟨935415,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09803 {P : Nat → Prop} (L : Laws P) : AtRow P 152743 248832 :=
  makeRow L 152743 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨522545,0⟩ ⟨1355319,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09804 {P : Nat → Prop} (L : Laws P) : AtRow P 137191 248832 :=
  makeRow L 137191 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨370837,0⟩ ⟨1302831,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09805 {P : Nat → Prop} (L : Laws P) : AtRow P 220135 248832 :=
  makeRow L 220135 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨446279,0⟩ ⟨1582767,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09806 {P : Nat → Prop} (L : Laws P) : AtRow P 33511 248832 :=
  makeRow L 33511 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨71573,0⟩ ⟨603014,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09807 {P : Nat → Prop} (L : Laws P) : AtRow P 199399 248832 :=
  makeRow L 199399 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨425867,0⟩ ⟨957308,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09808 {P : Nat → Prop} (L : Laws P) : AtRow P 167815 248832 :=
  makeRow L 167815 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨408715,0⟩ ⟨593235,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09809 {P : Nat → Prop} (L : Laws P) : AtRow P 74503 248832 :=
  makeRow L 74503 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨226562,0⟩ ⟨613833,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09810 {P : Nat → Prop} (L : Laws P) : AtRow P 198919 248832 :=
  makeRow L 198919 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨403268,0⟩ ⟨850029,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09811 {P : Nat → Prop} (L : Laws P) : AtRow P 40231 248832 :=
  makeRow L 40231 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H]
    ⟨104636,0⟩ ⟨1097539,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09812 {P : Nat → Prop} (L : Laws P) : AtRow P 164647 248832 :=
  makeRow L 164647 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H]
    ⟨563269,0⟩ ⟨1569931,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09813 {P : Nat → Prop} (L : Laws P) : AtRow P 83719 248832 :=
  makeRow L 83719 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨201155,0⟩ ⟨631329,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09814 {P : Nat → Prop} (L : Laws P) : AtRow P 97543 248832 :=
  makeRow L 97543 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨333703,0⟩ ⟨986359,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09815 {P : Nat → Prop} (L : Laws P) : AtRow P 221959 248832 :=
  makeRow L 221959 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨599969,0⟩ ⟨893769,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09816 {P : Nat → Prop} (L : Laws P) : AtRow P 28423 248832 :=
  makeRow L 28423 248832
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨61535,0⟩ ⟨526353,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09817 {P : Nat → Prop} (L : Laws P) : AtRow P 12007 248832 :=
  makeRow L 12007 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨25646,0⟩ ⟨557087,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09818 {P : Nat → Prop} (L : Laws P) : AtRow P 205543 248832 :=
  makeRow L 205543 248832
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    ⟨438989,0⟩ ⟨970430,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09819 {P : Nat → Prop} (L : Laws P) : AtRow P 127 248832 :=
  makeRow L 127 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨346,0⟩ ⟨663893,663552⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09820 {P : Nat → Prop} (L : Laws P) : AtRow P 10495 248832 :=
  makeRow L 10495 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨31918,0⟩ ⟨777983,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09821 {P : Nat → Prop} (L : Laws P) : AtRow P 134911 248832 :=
  makeRow L 134911 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨474221,0⟩ ⟨1295135,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09822 {P : Nat → Prop} (L : Laws P) : AtRow P 185023 248832 :=
  makeRow L 185023 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨444559,0⟩ ⟨1464263,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09823 {P : Nat → Prop} (L : Laws P) : AtRow P 54559 248832 :=
  makeRow L 54559 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨119728,0⟩ ⟨767961,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09824 {P : Nat → Prop} (L : Laws P) : AtRow P 178975 248832 :=
  makeRow L 178975 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I]
    ⟨459214,0⟩ ⟨1082889,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09825 {P : Nat → Prop} (L : Laws P) : AtRow P 89119 248832 :=
  makeRow L 89119 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨285506,0⟩ ⟨1140587,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09826 {P : Nat → Prop} (L : Laws P) : AtRow P 213535 248832 :=
  makeRow L 213535 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨730517,0⟩ ⟨1560491,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09827 {P : Nat → Prop} (L : Laws P) : AtRow P 26911 248832 :=
  makeRow L 26911 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨81838,0⟩ ⟨785223,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09828 {P : Nat → Prop} (L : Laws P) : AtRow P 192799 248832 :=
  makeRow L 192799 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨694864,0⟩ ⟨1257615,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09829 {P : Nat → Prop} (L : Laws P) : AtRow P 38431 248832 :=
  makeRow L 38431 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨92341,0⟩ ⟨1090705,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09830 {P : Nat → Prop} (L : Laws P) : AtRow P 162847 248832 :=
  makeRow L 162847 248832
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨521702,0⟩ ⟨586161,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09831 {P : Nat → Prop} (L : Laws P) : AtRow P 28927 248832 :=
  makeRow L 28927 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.I,.I,.I,.I]
    ⟨111335,0⟩ ⟨833279,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09832 {P : Nat → Prop} (L : Laws P) : AtRow P 153343 248832 :=
  makeRow L 153343 248832
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨373468,0⟩ ⟨804352,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09833 {P : Nat → Prop} (L : Laws P) : AtRow P 194095 248832 :=
  makeRow L 194095 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨414539,0⟩ ⟨945980,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09834 {P : Nat → Prop} (L : Laws P) : AtRow P 88111 248832 :=
  makeRow L 88111 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨282277,0⟩ ⟨639667,472392⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09835 {P : Nat → Prop} (L : Laws P) : AtRow P 212527 248832 :=
  makeRow L 212527 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    ⟨453905,0⟩ ⟨985346,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09836 {P : Nat → Prop} (L : Laws P) : AtRow P 150319 248832 :=
  makeRow L 150319 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨342835,0⟩ ⟨1347137,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09837 {P : Nat → Prop} (L : Laws P) : AtRow P 233263 248832 :=
  makeRow L 233263 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨719018,0⟩ ⟨1627073,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09838 {P : Nat → Prop} (L : Laws P) : AtRow P 119215 248832 :=
  makeRow L 119215 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨381922,0⟩ ⟨786056,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09839 {P : Nat → Prop} (L : Laws P) : AtRow P 243631 248832 :=
  makeRow L 243631 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I]
    ⟨667535,0⟩ ⟨1869823,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09840 {P : Nat → Prop} (L : Laws P) : AtRow P 124399 248832 :=
  makeRow L 124399 248832
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨448346,0⟩ ⟨1259657,839808⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09841 {P : Nat → Prop} (L : Laws P) : AtRow P 61435 248832 :=
  makeRow L 61435 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I]
    ⟨221420,0⟩ ⟨1178047,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09842 {P : Nat → Prop} (L : Laws P) : AtRow P 185851 248832 :=
  makeRow L 185851 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨396932,0⟩ ⟨928373,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09843 {P : Nat → Prop} (L : Laws P) : AtRow P 102907 248832 :=
  makeRow L 102907 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨219785,0⟩ ⟨751226,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09844 {P : Nat → Prop} (L : Laws P) : AtRow P 227323 248832 :=
  makeRow L 227323 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I]
    ⟨546194,0⟩ ⟨1807903,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09845 {P : Nat → Prop} (L : Laws P) : AtRow P 176635 248832 :=
  makeRow L 176635 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨377249,0⟩ ⟨908690,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09846 {P : Nat → Prop} (L : Laws P) : AtRow P 238843 248832 :=
  makeRow L 238843 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I]
    ⟨765164,0⟩ ⟨1851643,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09847 {P : Nat → Prop} (L : Laws P) : AtRow P 100603 248832 :=
  makeRow L 100603 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.I]
    ⟨362584,0⟩ ⟨1326763,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09848 {P : Nat → Prop} (L : Laws P) : AtRow P 204283 248832 :=
  makeRow L 204283 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨436298,0⟩ ⟨967739,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09849 {P : Nat → Prop} (L : Laws P) : AtRow P 5563 248832 :=
  makeRow L 5563 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨17825,0⟩ ⟨643940,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09850 {P : Nat → Prop} (L : Laws P) : AtRow P 56827 248832 :=
  makeRow L 56827 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨121370,0⟩ ⟨652811,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09851 {P : Nat → Prop} (L : Laws P) : AtRow P 181243 248832 :=
  makeRow L 181243 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨580636,0⟩ ⟨1632945,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09852 {P : Nat → Prop} (L : Laws P) : AtRow P 98299 248832 :=
  makeRow L 98299 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨336290,0⟩ ⟨1318017,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09853 {P : Nat → Prop} (L : Laws P) : AtRow P 222715 248832 :=
  makeRow L 222715 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨475664,0⟩ ⟨1007105,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09854 {P : Nat → Prop} (L : Laws P) : AtRow P 230923 248832 :=
  makeRow L 230923 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨592502,0⟩ ⟨1439267,746496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09855 {P : Nat → Prop} (L : Laws P) : AtRow P 54667 248832 :=
  makeRow L 54667 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨189574,0⟩ ⟨719407,589824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09856 {P : Nat → Prop} (L : Laws P) : AtRow P 33931 248832 :=
  makeRow L 33931 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨81529,0⟩ ⟨357873,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09857 {P : Nat → Prop} (L : Laws P) : AtRow P 158347 248832 :=
  makeRow L 158347 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨507286,0⟩ ⟨515337,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09858 {P : Nat → Prop} (L : Laws P) : AtRow P 75403 248832 :=
  makeRow L 75403 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨152866,0⟩ ⟨410361,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09859 {P : Nat → Prop} (L : Laws P) : AtRow P 199819 248832 :=
  makeRow L 199819 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨512696,0⟩ ⟨567825,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09860 {P : Nat → Prop} (L : Laws P) : AtRow P 185995 248832 :=
  makeRow L 185995 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨636302,0⟩ ⟨1650987,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09861 {P : Nat → Prop} (L : Laws P) : AtRow P 248203 248832 :=
  makeRow L 248203 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨604499,0⟩ ⟨559165,279936⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09862 {P : Nat → Prop} (L : Laws P) : AtRow P 5131 248832 :=
  makeRow L 5131 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨12331,0⟩ ⟨964269,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09863 {P : Nat → Prop} (L : Laws P) : AtRow P 129547 248832 :=
  makeRow L 129547 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨415022,0⟩ ⟨1436661,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09864 {P : Nat → Prop} (L : Laws P) : AtRow P 46603 248832 :=
  makeRow L 46603 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨159436,0⟩ ⟨373911,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09865 {P : Nat → Prop} (L : Laws P) : AtRow P 88075 248832 :=
  makeRow L 88075 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨301313,0⟩ ⟨1197895,884736⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09866 {P : Nat → Prop} (L : Laws P) : AtRow P 212491 248832 :=
  makeRow L 212491 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨510557,0⟩ ⟨583863,314928⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09867 {P : Nat → Prop} (L : Laws P) : AtRow P 139915 248832 :=
  makeRow L 139915 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨448237,0⟩ ⟨1476027,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09868 {P : Nat → Prop} (L : Laws P) : AtRow P 98443 248832 :=
  makeRow L 98443 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨354799,0⟩ ⟨1318563,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09869 {P : Nat → Prop} (L : Laws P) : AtRow P 222859 248832 :=
  makeRow L 222859 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨602402,0⟩ ⟨1790955,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09870 {P : Nat → Prop} (L : Laws P) : AtRow P 77707 248832 :=
  makeRow L 77707 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨186710,0⟩ ⟨1239831,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09871 {P : Nat → Prop} (L : Laws P) : AtRow P 13963 248832 :=
  makeRow L 13963 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨53744,0⟩ ⟨997803,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09872 {P : Nat → Prop} (L : Laws P) : AtRow P 138379 248832 :=
  makeRow L 138379 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨498731,0⟩ ⟨551323,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09873 {P : Nat → Prop} (L : Laws P) : AtRow P 96907 248832 :=
  makeRow L 96907 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨310456,0⟩ ⟨1312731,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09874 {P : Nat → Prop} (L : Laws P) : AtRow P 221323 248832 :=
  makeRow L 221323 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨598250,0⟩ ⟨669421,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09875 {P : Nat → Prop} (L : Laws P) : AtRow P 76171 248832 :=
  makeRow L 76171 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    ⟨293162,0⟩ ⟨1234000,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09876 {P : Nat → Prop} (L : Laws P) : AtRow P 168331 248832 :=
  makeRow L 168331 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    ⟨575872,0⟩ ⟨1583920,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09877 {P : Nat → Prop} (L : Laws P) : AtRow P 85387 248832 :=
  makeRow L 85387 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    ⟨219088,0⟩ ⟨1268992,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09878 {P : Nat → Prop} (L : Laws P) : AtRow P 209803 248832 :=
  makeRow L 209803 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨646705,0⟩ ⟨917271,497664⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09879 {P : Nat → Prop} (L : Laws P) : AtRow P 23179 248832 :=
  makeRow L 23179 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨74260,0⟩ ⟨1032795,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09880 {P : Nat → Prop} (L : Laws P) : AtRow P 147595 248832 :=
  makeRow L 147595 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨531946,0⟩ ⟨564445,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09881 {P : Nat → Prop} (L : Laws P) : AtRow P 106123 248832 :=
  makeRow L 106123 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨286859,0⟩ ⟨1347723,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09882 {P : Nat → Prop} (L : Laws P) : AtRow P 230539 248832 :=
  makeRow L 230539 248832
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨553921,0⟩ ⟨682543,354294⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09883 {P : Nat → Prop} (L : Laws P) : AtRow P 32251 248832 :=
  makeRow L 32251 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨68882,0⟩ ⟨600323,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09884 {P : Nat → Prop} (L : Laws P) : AtRow P 115195 248832 :=
  makeRow L 115195 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨246029,0⟩ ⟨777470,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09885 {P : Nat → Prop} (L : Laws P) : AtRow P 192955 248832 :=
  makeRow L 192955 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨521570,0⟩ ⟨1118276,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09886 {P : Nat → Prop} (L : Laws P) : AtRow P 571 248832 :=
  makeRow L 571 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1256,0⟩ ⟨631304,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09887 {P : Nat → Prop} (L : Laws P) : AtRow P 83515 248832 :=
  makeRow L 83515 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨225748,0⟩ ⟨841256,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09888 {P : Nat → Prop} (L : Laws P) : AtRow P 73147 248832 :=
  makeRow L 73147 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨234338,0⟩ ⟨815012,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09889 {P : Nat → Prop} (L : Laws P) : AtRow P 239035 248832 :=
  makeRow L 239035 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨765779,0⟩ ⟨1234916,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09890 {P : Nat → Prop} (L : Laws P) : AtRow P 55867 248832 :=
  makeRow L 55867 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨161264,0⟩ ⟨771272,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09891 {P : Nat → Prop} (L : Laws P) : AtRow P 221755 248832 :=
  makeRow L 221755 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨758638,0⟩ ⟨1191176,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09892 {P : Nat → Prop} (L : Laws P) : AtRow P 183739 248832 :=
  makeRow L 183739 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨588632,0⟩ ⟨1094948,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09893 {P : Nat → Prop} (L : Laws P) : AtRow P 43771 248832 :=
  makeRow L 43771 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨149747,0⟩ ⟨833235,708588⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09894 {P : Nat → Prop} (L : Laws P) : AtRow P 105979 248832 :=
  makeRow L 105979 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨226346,0⟩ ⟨757787,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09895 {P : Nat → Prop} (L : Laws P) : AtRow P 161275 248832 :=
  makeRow L 161275 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨344444,0⟩ ⟨875885,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09896 {P : Nat → Prop} (L : Laws P) : AtRow P 244219 248832 :=
  makeRow L 244219 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨521591,0⟩ ⟨1053032,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09897 {P : Nat → Prop} (L : Laws P) : AtRow P 212539 248832 :=
  makeRow L 212539 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨613499,0⟩ ⟨1167848,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09898 {P : Nat → Prop} (L : Laws P) : AtRow P 36283 248832 :=
  makeRow L 36283 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨116240,0⟩ ⟨721700,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09899 {P : Nat → Prop} (L : Laws P) : AtRow P 202171 248832 :=
  makeRow L 202171 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨647681,0⟩ ⟨1141604,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09900 {P : Nat → Prop} (L : Laws P) : AtRow P 119227 248832 :=
  makeRow L 119227 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨429706,0⟩ ⟨931652,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09901 {P : Nat → Prop} (L : Laws P) : AtRow P 91579 248832 :=
  makeRow L 91579 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨293387,0⟩ ⟨861668,629856⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09902 {P : Nat → Prop} (L : Laws P) : AtRow P 55291 248832 :=
  makeRow L 55291 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I,.I]
    ⟨132851,0⟩ ⟨1154719,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09903 {P : Nat → Prop} (L : Laws P) : AtRow P 179707 248832 :=
  makeRow L 179707 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨383810,0⟩ ⟨915251,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09904 {P : Nat → Prop} (L : Laws P) : AtRow P 82939 248832 :=
  makeRow L 82939 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨265708,0⟩ ⟨1259697,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09905 {P : Nat → Prop} (L : Laws P) : AtRow P 207355 248832 :=
  makeRow L 207355 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨442859,0⟩ ⟨974300,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09906 {P : Nat → Prop} (L : Laws P) : AtRow P 124411 248832 :=
  makeRow L 124411 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    ⟨265712,0⟩ ⟨797153,531441⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09907 {P : Nat → Prop} (L : Laws P) : AtRow P 248827 248832 :=
  makeRow L 248827 248832
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨797149,0⟩ ⟨1889553,944784⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09908 {P : Nat → Prop} (L : Laws P) : AtRow P 480678 746496 :=
  makeRow L 480678 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1539910,0⟩ ⟨4659429,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09909 {P : Nat → Prop} (L : Laws P) : AtRow P 729510 746496 :=
  makeRow L 729510 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨2495692,0⟩ ⟨4981523,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09910 {P : Nat → Prop} (L : Laws P) : AtRow P 115206 746496 :=
  makeRow L 115206 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨369079,0⟩ ⟨2723407,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09911 {P : Nat → Prop} (L : Laws P) : AtRow P 364038 746496 :=
  makeRow L 364038 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨1312021,0⟩ ⟨3948568,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09912 {P : Nat → Prop} (L : Laws P) : AtRow P 612870 746496 :=
  makeRow L 612870 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨1963402,0⟩ ⟨4587863,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09913 {P : Nat → Prop} (L : Laws P) : AtRow P 239622 746496 :=
  makeRow L 239622 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨546508,0⟩ ⟨3328151,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09914 {P : Nat → Prop} (L : Laws P) : AtRow P 488454 746496 :=
  makeRow L 488454 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨1173616,0⟩ ⟨3903055,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09915 {P : Nat → Prop} (L : Laws P) : AtRow P 737286 746496 :=
  makeRow L 737286 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨1681529,0⟩ ⟨5275672,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09916 {P : Nat → Prop} (L : Laws P) : AtRow P 508614 746496 :=
  makeRow L 508614 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1567765,0⟩ ⟨1983385,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09917 {P : Nat → Prop} (L : Laws P) : AtRow P 674502 746496 :=
  makeRow L 674502 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨2430953,0⟩ ⟨4795871,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09918 {P : Nat → Prop} (L : Laws P) : AtRow P 48966 746496 :=
  makeRow L 48966 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨148906,0⟩ ⟨2514055,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09919 {P : Nat → Prop} (L : Laws P) : AtRow P 297798 746496 :=
  makeRow L 297798 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1146133,0⟩ ⟨3132885,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09920 {P : Nat → Prop} (L : Laws P) : AtRow P 546630 746496 :=
  makeRow L 546630 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨1313396,0⟩ ⟨2909536,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09921 {P : Nat → Prop} (L : Laws P) : AtRow P 214854 746496 :=
  makeRow L 214854 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨774352,0⟩ ⟨1922702,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09922 {P : Nat → Prop} (L : Laws P) : AtRow P 463686 746496 :=
  makeRow L 463686 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1253369,0⟩ ⟨4302872,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09923 {P : Nat → Prop} (L : Laws P) : AtRow P 712518 746496 :=
  makeRow L 712518 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1925974,0⟩ ⟨5539697,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09924 {P : Nat → Prop} (L : Laws P) : AtRow P 204486 746496 :=
  makeRow L 204486 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨414554,0⟩ ⟨2852949,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09925 {P : Nat → Prop} (L : Laws P) : AtRow P 453318 746496 :=
  makeRow L 453318 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨1326362,0⟩ ⟨2699584,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09926 {P : Nat → Prop} (L : Laws P) : AtRow P 702150 746496 :=
  makeRow L 702150 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨2402092,0⟩ ⟨4578439,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09927 {P : Nat → Prop} (L : Laws P) : AtRow P 121542 746496 :=
  makeRow L 121542 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨328537,0⟩ ⟨1736078,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09928 {P : Nat → Prop} (L : Laws P) : AtRow P 619206 746496 :=
  makeRow L 619206 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1673747,0⟩ ⟨5185403,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09929 {P : Nat → Prop} (L : Laws P) : AtRow P 56742 746496 :=
  makeRow L 56742 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨181783,0⟩ ⟨1807288,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09930 {P : Nat → Prop} (L : Laws P) : AtRow P 305574 746496 :=
  makeRow L 305574 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨1101313,0⟩ ⟨3325063,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09931 {P : Nat → Prop} (L : Laws P) : AtRow P 554406 746496 :=
  makeRow L 554406 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨1776106,0⟩ ⟨2601806,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09932 {P : Nat → Prop} (L : Laws P) : AtRow P 277926 746496 :=
  makeRow L 277926 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨890371,0⟩ ⟨3457427,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09933 {P : Nat → Prop} (L : Laws P) : AtRow P 194982 746496 :=
  makeRow L 194982 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨468488,0⟩ ⟨1882958,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09934 {P : Nat → Prop} (L : Laws P) : AtRow P 692646 746496 :=
  makeRow L 692646 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H]
    ⟨2106292,0⟩ ⟨3411302,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09935 {P : Nat → Prop} (L : Laws P) : AtRow P 18726 746496 :=
  makeRow L 18726 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨44996,0⟩ ⟨1209241,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09936 {P : Nat → Prop} (L : Laws P) : AtRow P 516390 746496 :=
  makeRow L 516390 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨1324949,0⟩ ⟨4795023,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09937 {P : Nat → Prop} (L : Laws P) : AtRow P 143142 746496 :=
  makeRow L 143142 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨435289,0⟩ ⟨3377847,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09938 {P : Nat → Prop} (L : Laws P) : AtRow P 391974 746496 :=
  makeRow L 391974 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1412704,0⟩ ⟨1799065,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09939 {P : Nat → Prop} (L : Laws P) : AtRow P 557862 746496 :=
  makeRow L 557862 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨1719568,0⟩ ⟨4402211,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09940 {P : Nat → Prop} (L : Laws P) : AtRow P 184614 746496 :=
  makeRow L 184614 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨499024,0⟩ ⟨3142499,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09941 {P : Nat → Prop} (L : Laws P) : AtRow P 101670 746496 :=
  makeRow L 101670 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨325715,0⟩ ⟨1696334,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09942 {P : Nat → Prop} (L : Laws P) : AtRow P 350502 746496 :=
  makeRow L 350502 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1348975,0⟩ ⟨2468247,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09943 {P : Nat → Prop} (L : Laws P) : AtRow P 599334 746496 :=
  makeRow L 599334 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1920038,0⟩ ⟨3028120,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09944 {P : Nat → Prop} (L : Laws P) : AtRow P 226086 746496 :=
  makeRow L 226086 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨773455,0⟩ ⟨2188312,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09945 {P : Nat → Prop} (L : Laws P) : AtRow P 474918 746496 :=
  makeRow L 474918 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨1141093,0⟩ ⟨2442830,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09946 {P : Nat → Prop} (L : Laws P) : AtRow P 723750 746496 :=
  makeRow L 723750 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1856990,0⟩ ⟨3308055,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09947 {P : Nat → Prop} (L : Laws P) : AtRow P 41622 746496 :=
  makeRow L 41622 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨150013,0⟩ ⟨2659901,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09948 {P : Nat → Prop} (L : Laws P) : AtRow P 290454 746496 :=
  makeRow L 290454 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨930506,0⟩ ⟨3499709,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09949 {P : Nat → Prop} (L : Laws P) : AtRow P 539286 746496 :=
  makeRow L 539286 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨1402574,0⟩ ⟨2571566,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09950 {P : Nat → Prop} (L : Laws P) : AtRow P 166038 746496 :=
  makeRow L 166038 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨398944,0⟩ ⟨1825070,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09951 {P : Nat → Prop} (L : Laws P) : AtRow P 414870 746496 :=
  makeRow L 414870 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.R,.H]
    ⟨898147,0⟩ ⟨3919613,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09952 {P : Nat → Prop} (L : Laws P) : AtRow P 663702 746496 :=
  makeRow L 663702 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨2270560,0⟩ ⟨4759421,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09953 {P : Nat → Prop} (L : Laws P) : AtRow P 27798 746496 :=
  makeRow L 27798 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨56357,0⟩ ⟨1742164,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09954 {P : Nat → Prop} (L : Laws P) : AtRow P 276630 746496 :=
  makeRow L 276630 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨996997,0⟩ ⟨2046254,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09955 {P : Nat → Prop} (L : Laws P) : AtRow P 193686 746496 :=
  makeRow L 193686 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨523546,0⟩ ⟨1880366,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09956 {P : Nat → Prop} (L : Laws P) : AtRow P 442518 746496 :=
  makeRow L 442518 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨1594868,0⟩ ⟨4012925,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09957 {P : Nat → Prop} (L : Laws P) : AtRow P 691350 746496 :=
  makeRow L 691350 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H]
    ⟨1868756,0⟩ ⟨4852733,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09958 {P : Nat → Prop} (L : Laws P) : AtRow P 183318 746496 :=
  makeRow L 183318 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨557461,0⟩ ⟨1859630,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09959 {P : Nat → Prop} (L : Laws P) : AtRow P 680982 746496 :=
  makeRow L 680982 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1636205,0⟩ ⟨3211828,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09960 {P : Nat → Prop} (L : Laws P) : AtRow P 100374 746496 :=
  makeRow L 100374 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨271319,0⟩ ⟨1693742,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09961 {P : Nat → Prop} (L : Laws P) : AtRow P 349206 746496 :=
  makeRow L 349206 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨1061915,0⟩ ⟨3697997,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09962 {P : Nat → Prop} (L : Laws P) : AtRow P 598038 746496 :=
  makeRow L 598038 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H]
    ⟨2155372,0⟩ ⟨4537805,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09963 {P : Nat → Prop} (L : Laws P) : AtRow P 38166 746496 :=
  makeRow L 38166 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H]
    ⟨137557,0⟩ ⟨2648237,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09964 {P : Nat → Prop} (L : Laws P) : AtRow P 286998 746496 :=
  makeRow L 286998 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨589768,0⟩ ⟨2066990,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09965 {P : Nat → Prop} (L : Laws P) : AtRow P 535830 746496 :=
  makeRow L 535830 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨1468139,0⟩ ⟨4327853,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09966 {P : Nat → Prop} (L : Laws P) : AtRow P 121110 746496 :=
  makeRow L 121110 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨290995,0⟩ ⟨1952116,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09967 {P : Nat → Prop} (L : Laws P) : AtRow P 369942 746496 :=
  makeRow L 369942 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨749981,0⟩ ⟨2232878,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09968 {P : Nat → Prop} (L : Laws P) : AtRow P 64662 746496 :=
  makeRow L 64662 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨221216,0⟩ ⟨2737661,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09969 {P : Nat → Prop} (L : Laws P) : AtRow P 313494 746496 :=
  makeRow L 313494 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨753238,0⟩ ⟨4024654,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09970 {P : Nat → Prop} (L : Laws P) : AtRow P 562326 746496 :=
  makeRow L 562326 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨1667755,0⟩ ⟨4653592,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09971 {P : Nat → Prop} (L : Laws P) : AtRow P 157974 746496 :=
  makeRow L 157974 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨569353,0⟩ ⟨3052589,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09972 {P : Nat → Prop} (L : Laws P) : AtRow P 655638 746496 :=
  makeRow L 655638 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨1993753,0⟩ ⟨4985368,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09973 {P : Nat → Prop} (L : Laws P) : AtRow P 127806 746496 :=
  makeRow L 127806 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨259102,0⟩ ⟨2331475,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09974 {P : Nat → Prop} (L : Laws P) : AtRow P 376638 746496 :=
  makeRow L 376638 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨773974,0⟩ ⟨2995027,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09975 {P : Nat → Prop} (L : Laws P) : AtRow P 625470 746496 :=
  makeRow L 625470 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨2139766,0⟩ ⟨4336093,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09976 {P : Nat → Prop} (L : Laws P) : AtRow P 210750 746496 :=
  makeRow L 210750 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨506374,0⟩ ⟨2153805,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09977 {P : Nat → Prop} (L : Laws P) : AtRow P 459582 746496 :=
  makeRow L 459582 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨1593707,0⟩ ⟨1608105,995328⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09978 {P : Nat → Prop} (L : Laws P) : AtRow P 708414 746496 :=
  makeRow L 708414 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨1914881,0⟩ ⟨2909822,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09979 {P : Nat → Prop} (L : Laws P) : AtRow P 79422 746496 :=
  makeRow L 79422 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨271711,0⟩ ⟨1858317,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09980 {P : Nat → Prop} (L : Laws P) : AtRow P 328254 746496 :=
  makeRow L 328254 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨788702,0⟩ ⟨3060521,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09981 {P : Nat → Prop} (L : Laws P) : AtRow P 577086 746496 :=
  makeRow L 577086 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨1665767,0⟩ ⟨3769109,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09982 {P : Nat → Prop} (L : Laws P) : AtRow P 155454 746496 :=
  makeRow L 155454 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨531820,0⟩ ⟨3044084,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09983 {P : Nat → Prop} (L : Laws P) : AtRow P 428862 746496 :=
  makeRow L 428862 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1304143,0⟩ ⟨2644557,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09984 {P : Nat → Prop} (L : Laws P) : AtRow P 677694 746496 :=
  makeRow L 677694 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨1628305,0⟩ ⟨3797843,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09985 {P : Nat → Prop} (L : Laws P) : AtRow P 615486 746496 :=
  makeRow L 615486 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1998685,0⟩ ⟨3064461,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09986 {P : Nat → Prop} (L : Laws P) : AtRow P 242238 746496 :=
  makeRow L 242238 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨873046,0⟩ ⟨2224653,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09987 {P : Nat → Prop} (L : Laws P) : AtRow P 8958 746496 :=
  makeRow L 8958 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨28702,0⟩ ⟨1699773,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09988 {P : Nat → Prop} (L : Laws P) : AtRow P 137982 746496 :=
  makeRow L 137982 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨442045,0⟩ ⟨3358255,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09989 {P : Nat → Prop} (L : Laws P) : AtRow P 386814 746496 :=
  makeRow L 386814 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨929405,0⟩ ⟨1790911,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09990 {P : Nat → Prop} (L : Laws P) : AtRow P 635646 746496 :=
  makeRow L 635646 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨2036368,0⟩ ⟨3685715,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09991 {P : Nat → Prop} (L : Laws P) : AtRow P 75774 746496 :=
  makeRow L 75774 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨182066,0⟩ ⟨2192723,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09992 {P : Nat → Prop} (L : Laws P) : AtRow P 324606 746496 :=
  makeRow L 324606 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I]
    ⟨1039916,0⟩ ⟨4066843,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09993 {P : Nat → Prop} (L : Laws P) : AtRow P 573438 746496 :=
  makeRow L 573438 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1162526,0⟩ ⟨2085823,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09994 {P : Nat → Prop} (L : Laws P) : AtRow P 241662 746496 :=
  makeRow L 241662 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨662141,0⟩ ⟨2635091,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09995 {P : Nat → Prop} (L : Laws P) : AtRow P 490494 746496 :=
  makeRow L 490494 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨1571357,0⟩ ⟨4696699,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09996 {P : Nat → Prop} (L : Laws P) : AtRow P 165630 746496 :=
  makeRow L 165630 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨397964,0⟩ ⟨3078428,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09997 {P : Nat → Prop} (L : Laws P) : AtRow P 414462 746496 :=
  makeRow L 414462 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨1327780,0⟩ ⟨4408015,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09998 {P : Nat → Prop} (L : Laws P) : AtRow P 663294 746496 :=
  makeRow L 663294 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I]
    ⟨2552810,0⟩ ⟨5352799,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l09999 {P : Nat → Prop} (L : Laws P) : AtRow P 331518 746496 :=
  makeRow L 331518 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨896113,0⟩ ⟨3638300,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10000 {P : Nat → Prop} (L : Laws P) : AtRow P 580350 746496 :=
  makeRow L 580350 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨1859221,0⟩ ⟨3778403,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10001 {P : Nat → Prop} (L : Laws P) : AtRow P 385446 746496 :=
  makeRow L 385446 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨781412,0⟩ ⟨3395829,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10002 {P : Nat → Prop} (L : Laws P) : AtRow P 551334 746496 :=
  makeRow L 551334 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1987048,0⟩ ⟨2920119,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10003 {P : Nat → Prop} (L : Laws P) : AtRow P 253254 746496 :=
  makeRow L 253254 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨925202,0⟩ ⟨2249440,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10004 {P : Nat → Prop} (L : Laws P) : AtRow P 502086 746496 :=
  makeRow L 502086 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨1031762,0⟩ ⟨3745749,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10005 {P : Nat → Prop} (L : Laws P) : AtRow P 128838 746496 :=
  makeRow L 128838 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨309563,0⟩ ⟨2626005,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10006 {P : Nat → Prop} (L : Laws P) : AtRow P 626502 746496 :=
  makeRow L 626502 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨2257958,0⟩ ⟨3089248,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10007 {P : Nat → Prop} (L : Laws P) : AtRow P 222150 746496 :=
  makeRow L 222150 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨800647,0⟩ ⟨2905941,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10008 {P : Nat → Prop} (L : Laws P) : AtRow P 719814 746496 :=
  makeRow L 719814 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1846891,0⟩ ⟨3299200,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10009 {P : Nat → Prop} (L : Laws P) : AtRow P 35526 746496 :=
  makeRow L 35526 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨128042,0⟩ ⟨2346069,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10010 {P : Nat → Prop} (L : Laws P) : AtRow P 533190 746496 :=
  makeRow L 533190 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1249457,0⟩ ⟨2879296,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10011 {P : Nat → Prop} (L : Laws P) : AtRow P 201414 746496 :=
  makeRow L 201414 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨459367,0⟩ ⟨2132799,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10012 {P : Nat → Prop} (L : Laws P) : AtRow P 699078 746496 :=
  makeRow L 699078 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1889645,0⟩ ⟨2891150,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10013 {P : Nat → Prop} (L : Laws P) : AtRow P 268806 746496 :=
  makeRow L 268806 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨861154,0⟩ ⟨3045909,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10014 {P : Nat → Prop} (L : Laws P) : AtRow P 144390 746496 :=
  makeRow L 144390 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨346930,0⟩ ⟨2536939,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10015 {P : Nat → Prop} (L : Laws P) : AtRow P 642054 746496 :=
  makeRow L 642054 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨1301630,0⟩ ⟨4165653,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10016 {P : Nat → Prop} (L : Laws P) : AtRow P 185862 746496 :=
  makeRow L 185862 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨669863,0⟩ ⟨1864718,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10017 {P : Nat → Prop} (L : Laws P) : AtRow P 434694 746496 :=
  makeRow L 434694 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1392595,0⟩ ⟨2657679,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10018 {P : Nat → Prop} (L : Laws P) : AtRow P 10758 746496 :=
  makeRow L 10758 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨34468,0⟩ ⟨1514510,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10019 {P : Nat → Prop} (L : Laws P) : AtRow P 259590 746496 :=
  makeRow L 259590 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨948349,0⟩ ⟨2148742,1594323⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10020 {P : Nat → Prop} (L : Laws P) : AtRow P 384006 746496 :=
  makeRow L 384006 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1167739,0⟩ ⟨2261006,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10021 {P : Nat → Prop} (L : Laws P) : AtRow P 632838 746496 :=
  makeRow L 632838 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I]
    ⟨2435594,0⟩ ⟨3927871,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10022 {P : Nat → Prop} (L : Laws P) : AtRow P 570630 746496 :=
  makeRow L 570630 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1758925,0⟩ ⟨2634254,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10023 {P : Nat → Prop} (L : Laws P) : AtRow P 363270 746496 :=
  makeRow L 363270 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨884744,0⟩ ⟨3329301,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10024 {P : Nat → Prop} (L : Laws P) : AtRow P 612102 746496 :=
  makeRow L 612102 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨1861363,0⟩ ⟨4075797,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10025 {P : Nat → Prop} (L : Laws P) : AtRow P 238854 746496 :=
  makeRow L 238854 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨612851,0⟩ ⟨2956053,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10026 {P : Nat → Prop} (L : Laws P) : AtRow P 736518 746496 :=
  makeRow L 736518 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨2391715,0⟩ ⟨4449045,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10027 {P : Nat → Prop} (L : Laws P) : AtRow P 128262 746496 :=
  makeRow L 128262 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨277675,0⟩ ⟨3110253,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10028 {P : Nat → Prop} (L : Laws P) : AtRow P 377094 746496 :=
  makeRow L 377094 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨764480,0⟩ ⟨2528080,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10029 {P : Nat → Prop} (L : Laws P) : AtRow P 625926 746496 :=
  makeRow L 625926 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨2255882,0⟩ ⟨2168767,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10030 {P : Nat → Prop} (L : Laws P) : AtRow P 45318 746496 :=
  makeRow L 45318 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨155039,0⟩ ⟨1583630,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10031 {P : Nat → Prop} (L : Laws P) : AtRow P 294150 746496 :=
  makeRow L 294150 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1132093,0⟩ ⟨2341456,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10032 {P : Nat → Prop} (L : Laws P) : AtRow P 36678 746496 :=
  makeRow L 36678 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨132194,0⟩ ⟨2349525,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10033 {P : Nat → Prop} (L : Laws P) : AtRow P 285510 746496 :=
  makeRow L 285510 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨578813,0⟩ ⟨3096021,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10034 {P : Nat → Prop} (L : Laws P) : AtRow P 161094 746496 :=
  makeRow L 161094 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨435448,0⟩ ⟨1938380,1594323⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10035 {P : Nat → Prop} (L : Laws P) : AtRow P 409926 746496 :=
  makeRow L 409926 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1331165,0⟩ ⟨3469269,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10036 {P : Nat → Prop} (L : Laws P) : AtRow P 658758 746496 :=
  makeRow L 658758 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨1780658,0⟩ ⟨4215765,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10037 {P : Nat → Prop} (L : Laws P) : AtRow P 50502 746496 :=
  makeRow L 50502 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨153577,0⟩ ⟨1793248,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10038 {P : Nat → Prop} (L : Laws P) : AtRow P 299334 746496 :=
  makeRow L 299334 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨648025,0⟩ ⟨1652671,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10039 {P : Nat → Prop} (L : Laws P) : AtRow P 548166 746496 :=
  makeRow L 548166 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1780075,0⟩ ⟨4603245,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10040 {P : Nat → Prop} (L : Laws P) : AtRow P 174918 746496 :=
  makeRow L 174918 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨539174,0⟩ ⟨3276141,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10041 {P : Nat → Prop} (L : Laws P) : AtRow P 423750 746496 :=
  makeRow L 423750 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨1018151,0⟩ ⟨2633056,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10042 {P : Nat → Prop} (L : Laws P) : AtRow P 672582 746496 :=
  makeRow L 672582 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1818025,0⟩ ⟨2242495,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10043 {P : Nat → Prop} (L : Laws P) : AtRow P 91974 746496 :=
  makeRow L 91974 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨209768,0⟩ ⟨1676942,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10044 {P : Nat → Prop} (L : Laws P) : AtRow P 340806 746496 :=
  makeRow L 340806 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1228291,0⟩ ⟨2446432,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10045 {P : Nat → Prop} (L : Laws P) : AtRow P 465222 746496 :=
  makeRow L 465222 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1414711,0⟩ ⟨2423438,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10046 {P : Nat → Prop} (L : Laws P) : AtRow P 714054 746496 :=
  makeRow L 714054 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨2573501,0⟩ ⟨3286240,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10047 {P : Nat → Prop} (L : Laws P) : AtRow P 44454 746496 :=
  makeRow L 44454 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨142417,0⟩ ⟨2252356,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10048 {P : Nat → Prop} (L : Laws P) : AtRow P 542118 746496 :=
  makeRow L 542118 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨1736740,0⟩ ⟨3865845,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10049 {P : Nat → Prop} (L : Laws P) : AtRow P 708006 746496 :=
  makeRow L 708006 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨2268181,0⟩ ⟨4908947,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10050 {P : Nat → Prop} (L : Laws P) : AtRow P 255270 746496 :=
  makeRow L 255270 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨817790,0⟩ ⟨2003534,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10051 {P : Nat → Prop} (L : Laws P) : AtRow P 504102 746496 :=
  makeRow L 504102 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨1940131,0⟩ ⟨3334931,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10052 {P : Nat → Prop} (L : Laws P) : AtRow P 130854 746496 :=
  makeRow L 130854 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨314407,0⟩ ⟨2339603,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10053 {P : Nat → Prop} (L : Laws P) : AtRow P 628518 746496 :=
  makeRow L 628518 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨2265224,0⟩ ⟨2750030,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10054 {P : Nat → Prop} (L : Laws P) : AtRow P 462630 746496 :=
  makeRow L 462630 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1667353,0⟩ ⟨1910719,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10055 {P : Nat → Prop} (L : Laws P) : AtRow P 711462 746496 :=
  makeRow L 711462 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨2310350,0⟩ ⟨5183853,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10056 {P : Nat → Prop} (L : Laws P) : AtRow P 182694 746496 :=
  makeRow L 182694 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨563144,0⟩ ⟨1468351,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10057 {P : Nat → Prop} (L : Laws P) : AtRow P 431526 746496 :=
  makeRow L 431526 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1382446,0⟩ ⟨4188525,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10058 {P : Nat → Prop} (L : Laws P) : AtRow P 680358 746496 :=
  makeRow L 680358 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨2359297,0⟩ ⟨4280565,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10059 {P : Nat → Prop} (L : Laws P) : AtRow P 559398 746496 :=
  makeRow L 559398 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨1344074,0⟩ ⟨4958320,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10060 {P : Nat → Prop} (L : Laws P) : AtRow P 186150 746496 :=
  makeRow L 186150 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.I,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨670901,0⟩ ⟨3541144,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10061 {P : Nat → Prop} (L : Laws P) : AtRow P 145830 746496 :=
  makeRow L 145830 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨350390,0⟩ ⟨1784654,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10062 {P : Nat → Prop} (L : Laws P) : AtRow P 643494 746496 :=
  makeRow L 643494 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1739399,0⟩ ⟨4691219,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10063 {P : Nat → Prop} (L : Laws P) : AtRow P 228774 746496 :=
  makeRow L 228774 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨732907,0⟩ ⟨1733815,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10064 {P : Nat → Prop} (L : Laws P) : AtRow P 726438 746496 :=
  makeRow L 726438 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨2327230,0⟩ ⟨3491401,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10065 {P : Nat → Prop} (L : Laws P) : AtRow P 356646 746496 :=
  makeRow L 356646 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨1220107,0⟩ ⟨1961143,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10066 {P : Nat → Prop} (L : Laws P) : AtRow P 605478 746496 :=
  makeRow L 605478 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨1939721,0⟩ ⟨3849959,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10067 {P : Nat → Prop} (L : Laws P) : AtRow P 729894 746496 :=
  makeRow L 729894 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨2370205,0⟩ ⟨2624695,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10068 {P : Nat → Prop} (L : Laws P) : AtRow P 8454 746496 :=
  makeRow L 8454 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨17141,0⟩ ⟨2264853,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10069 {P : Nat → Prop} (L : Laws P) : AtRow P 257286 746496 :=
  makeRow L 257286 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨892201,0⟩ ⟨3387767,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10070 {P : Nat → Prop} (L : Laws P) : AtRow P 70662 746496 :=
  makeRow L 70662 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨169783,0⟩ ⟨2757911,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10071 {P : Nat → Prop} (L : Laws P) : AtRow P 568326 746496 :=
  makeRow L 568326 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨2048288,0⟩ ⟨3944469,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10072 {P : Nat → Prop} (L : Laws P) : AtRow P 195078 746496 :=
  makeRow L 195078 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨624958,0⟩ ⟨2824725,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10073 {P : Nat → Prop} (L : Laws P) : AtRow P 443910 746496 :=
  makeRow L 443910 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨1349903,0⟩ ⟨4017623,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10074 {P : Nat → Prop} (L : Laws P) : AtRow P 692742 746496 :=
  makeRow L 692742 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨2219281,0⟩ ⟨4857431,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10075 {P : Nat → Prop} (L : Laws P) : AtRow P 293574 746496 :=
  makeRow L 293574 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1129876,0⟩ ⟨3510239,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10076 {P : Nat → Prop} (L : Laws P) : AtRow P 542406 746496 :=
  makeRow L 542406 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨1906579,0⟩ ⟨2577806,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10077 {P : Nat → Prop} (L : Laws P) : AtRow P 210630 746496 :=
  makeRow L 210630 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨480386,0⟩ ⟨3230303,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10078 {P : Nat → Prop} (L : Laws P) : AtRow P 708294 746496 :=
  makeRow L 708294 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1637447,0⟩ ⟨4364373,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10079 {P : Nat → Prop} (L : Laws P) : AtRow P 13638 746496 :=
  makeRow L 13638 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨41476,0⟩ ⟨2565455,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10080 {P : Nat → Prop} (L : Laws P) : AtRow P 262470 746496 :=
  makeRow L 262470 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨757625,0⟩ ⟨2017934,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10081 {P : Nat → Prop} (L : Laws P) : AtRow P 108822 746496 :=
  makeRow L 108822 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨392206,0⟩ ⟨3247539,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10082 {P : Nat → Prop} (L : Laws P) : AtRow P 357654 746496 :=
  makeRow L 357654 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨871067,0⟩ ⟨1744831,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10083 {P : Nat → Prop} (L : Laws P) : AtRow P 606486 746496 :=
  makeRow L 606486 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1750631,0⟩ ⟨4810605,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10084 {P : Nat → Prop} (L : Laws P) : AtRow P 15510 746496 :=
  makeRow L 15510 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨42500,0⟩ ⟨2893245,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10085 {P : Nat → Prop} (L : Laws P) : AtRow P 264342 746496 :=
  makeRow L 264342 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨635140,0⟩ ⟨1597375,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10086 {P : Nat → Prop} (L : Laws P) : AtRow P 513174 746496 :=
  makeRow L 513174 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1560530,0⟩ ⟨4478829,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10087 {P : Nat → Prop} (L : Laws P) : AtRow P 139926 746496 :=
  makeRow L 139926 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨504307,0⟩ ⟨3151725,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10088 {P : Nat → Prop} (L : Laws P) : AtRow P 388758 746496 :=
  makeRow L 388758 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨1245434,0⟩ ⟨4310421,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10089 {P : Nat → Prop} (L : Laws P) : AtRow P 637590 746496 :=
  makeRow L 637590 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1454153,0⟩ ⟨2187199,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10090 {P : Nat → Prop} (L : Laws P) : AtRow P 345558 746496 :=
  makeRow L 345558 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I]
    ⟨1107038,0⟩ ⟨4146395,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10091 {P : Nat → Prop} (L : Laws P) : AtRow P 469974 746496 :=
  makeRow L 469974 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨1270366,0⟩ ⟨2052795,1259712⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10092 {P : Nat → Prop} (L : Laws P) : AtRow P 718806 746496 :=
  makeRow L 718806 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨2590628,0⟩ ⟨4172679,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10093 {P : Nat → Prop} (L : Laws P) : AtRow P 98838 746496 :=
  makeRow L 98838 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨203110,0⟩ ⟨2853005,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10094 {P : Nat → Prop} (L : Laws P) : AtRow P 347670 746496 :=
  makeRow L 347670 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1003556,0⟩ ⟨2593581,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10095 {P : Nat → Prop} (L : Laws P) : AtRow P 472086 746496 :=
  makeRow L 472086 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H]
    ⟨1701433,0⟩ ⟨4112717,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10096 {P : Nat → Prop} (L : Laws P) : AtRow P 720918 746496 :=
  makeRow L 720918 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨2633689,0⟩ ⟨3478317,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10097 {P : Nat → Prop} (L : Laws P) : AtRow P 103878 746496 :=
  makeRow L 103878 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨379496,0⟩ ⟨2421575,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10098 {P : Nat → Prop} (L : Laws P) : AtRow P 352710 746496 :=
  makeRow L 352710 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨859025,0⟩ ⟨3130163,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10099 {P : Nat → Prop} (L : Laws P) : AtRow P 477126 746496 :=
  makeRow L 477126 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨1632274,0⟩ ⟨3484457,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10100 {P : Nat → Prop} (L : Laws P) : AtRow P 725958 746496 :=
  makeRow L 725958 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨2124077,0⟩ ⟨4193045,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10101 {P : Nat → Prop} (L : Laws P) : AtRow P 325062 746496 :=
  makeRow L 325062 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1112056,0⟩ ⟨3809987,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10102 {P : Nat → Prop} (L : Laws P) : AtRow P 698310 746496 :=
  makeRow L 698310 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1791716,0⟩ ⟨5137091,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10103 {P : Nat → Prop} (L : Laws P) : AtRow P 421830 746496 :=
  makeRow L 421830 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨1645642,0⟩ ⟨2336654,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10104 {P : Nat → Prop} (L : Laws P) : AtRow P 670662 746496 :=
  makeRow L 670662 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1451906,0⟩ ⟨4251477,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10105 {P : Nat → Prop} (L : Laws P) : AtRow P 32166 746496 :=
  makeRow L 32166 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨103051,0⟩ ⟨2956485,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10106 {P : Nat → Prop} (L : Laws P) : AtRow P 115110 746496 :=
  makeRow L 115110 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨443027,0⟩ ⟨3063491,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10107 {P : Nat → Prop} (L : Laws P) : AtRow P 491814 746496 :=
  makeRow L 491814 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨1772534,0⟩ ⟨2476622,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10108 {P : Nat → Prop} (L : Laws P) : AtRow P 94662 746496 :=
  makeRow L 94662 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨369299,0⟩ ⟨2838911,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10109 {P : Nat → Prop} (L : Laws P) : AtRow P 343494 746496 :=
  makeRow L 343494 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨928484,0⟩ ⟨3269973,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10110 {P : Nat → Prop} (L : Laws P) : AtRow P 592326 746496 :=
  makeRow L 592326 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨1540519,0⟩ ⟨3812507,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10111 {P : Nat → Prop} (L : Laws P) : AtRow P 219078 746496 :=
  makeRow L 219078 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨843166,0⟩ ⟨2749625,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10112 {P : Nat → Prop} (L : Laws P) : AtRow P 467910 746496 :=
  makeRow L 467910 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨1686382,0⟩ ⟨4098623,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10113 {P : Nat → Prop} (L : Laws P) : AtRow P 716742 746496 :=
  makeRow L 716742 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.I]
    ⟨2068885,0⟩ ⟨4389717,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10114 {P : Nat → Prop} (L : Laws P) : AtRow P 210438 746496 :=
  makeRow L 210438 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H]
    ⟨719923,0⟩ ⟨3633362,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10115 {P : Nat → Prop} (L : Laws P) : AtRow P 72198 746496 :=
  makeRow L 72198 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨231298,0⟩ ⟨1842063,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10116 {P : Nat → Prop} (L : Laws P) : AtRow P 429822 746496 :=
  makeRow L 429822 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨1307063,0⟩ ⟨3349751,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10117 {P : Nat → Prop} (L : Laws P) : AtRow P 678654 746496 :=
  makeRow L 678654 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨2174149,0⟩ ⟨4504181,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10118 {P : Nat → Prop} (L : Laws P) : AtRow P 262206 746496 :=
  makeRow L 262206 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨909262,0⟩ ⟨3187999,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10119 {P : Nat → Prop} (L : Laws P) : AtRow P 511038 746496 :=
  makeRow L 511038 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨1966825,0⟩ ⟨4244180,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10120 {P : Nat → Prop} (L : Laws P) : AtRow P 137790 746496 :=
  makeRow L 137790 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨419014,0⟩ ⟨2984468,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10121 {P : Nat → Prop} (L : Laws P) : AtRow P 635454 746496 :=
  makeRow L 635454 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨2290222,0⟩ ⟨4367647,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10122 {P : Nat → Prop} (L : Laws P) : AtRow P 593982 746496 :=
  makeRow L 593982 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨2140754,0⟩ ⟨3817223,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10123 {P : Nat → Prop} (L : Laws P) : AtRow P 220734 746496 :=
  makeRow L 220734 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨795544,0⟩ ⟨2754341,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10124 {P : Nat → Prop} (L : Laws P) : AtRow P 407358 746496 :=
  makeRow L 407358 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨978766,0⟩ ⟨4381043,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10125 {P : Nat → Prop} (L : Laws P) : AtRow P 75582 746496 :=
  makeRow L 75582 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨272407,0⟩ ⟨2598175,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10126 {P : Nat → Prop} (L : Laws P) : AtRow P 324414 746496 :=
  makeRow L 324414 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    ⟨1109840,0⟩ ⟨3614324,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10127 {P : Nat → Prop} (L : Laws P) : AtRow P 103230 746496 :=
  makeRow L 103230 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨372052,0⟩ ⟨3226307,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10128 {P : Nat → Prop} (L : Laws P) : AtRow P 352062 746496 :=
  makeRow L 352062 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨869146,0⟩ ⟨3471989,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10129 {P : Nat → Prop} (L : Laws P) : AtRow P 386046 746496 :=
  makeRow L 386046 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨1236746,0⟩ ⟨3397629,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10130 {P : Nat → Prop} (L : Laws P) : AtRow P 634878 746496 :=
  makeRow L 634878 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨2201585,0⟩ ⟨4911555,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10131 {P : Nat → Prop} (L : Laws P) : AtRow P 199422 746496 :=
  makeRow L 199422 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨638875,0⟩ ⟨2837757,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10132 {P : Nat → Prop} (L : Laws P) : AtRow P 448254 746496 :=
  makeRow L 448254 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1533503,0⟩ ⟨4248003,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10133 {P : Nat → Prop} (L : Laws P) : AtRow P 144126 746496 :=
  makeRow L 144126 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨461728,0⟩ ⟨2374995,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10134 {P : Nat → Prop} (L : Laws P) : AtRow P 392958 746496 :=
  makeRow L 392958 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1416251,0⟩ ⟨2563773,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10135 {P : Nat → Prop} (L : Laws P) : AtRow P 310014 746496 :=
  makeRow L 310014 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨993169,0⟩ ⟨3169533,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10136 {P : Nat → Prop} (L : Laws P) : AtRow P 558846 746496 :=
  makeRow L 558846 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.I,.I,.I,.I]
    ⟨1342748,0⟩ ⟨3667135,2097152⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10137 {P : Nat → Prop} (L : Laws P) : AtRow P 175558 746496 :=
  makeRow L 175558 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.I,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨533863,0⟩ ⟨2625695,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10138 {P : Nat → Prop} (L : Laws P) : AtRow P 673222 746496 :=
  makeRow L 673222 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1661999,0⟩ ⟨3194368,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10139 {P : Nat → Prop} (L : Laws P) : AtRow P 380614 746496 :=
  makeRow L 380614 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨1042858,0⟩ ⟨3562227,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10140 {P : Nat → Prop} (L : Laws P) : AtRow P 629446 746496 :=
  makeRow L 629446 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.I,.D,.I,.I,.D,.D,.I,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨2153368,0⟩ ⟨4643807,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10141 {P : Nat → Prop} (L : Laws P) : AtRow P 7870 746496 :=
  makeRow L 7870 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨26929,0⟩ ⟨1788129,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10142 {P : Nat → Prop} (L : Laws P) : AtRow P 256702 746496 :=
  makeRow L 256702 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨878194,0⟩ ⟨2856766,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10143 {P : Nat → Prop} (L : Laws P) : AtRow P 381118 746496 :=
  makeRow L 381118 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨915719,0⟩ ⟨2672865,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10144 {P : Nat → Prop} (L : Laws P) : AtRow P 629950 746496 :=
  makeRow L 629950 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨2018120,0⟩ ⟨3919648,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10145 {P : Nat → Prop} (L : Laws P) : AtRow P 18238 746496 :=
  makeRow L 18238 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨62398,0⟩ ⟨2903603,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10146 {P : Nat → Prop} (L : Laws P) : AtRow P 267070 746496 :=
  makeRow L 267070 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨962542,0⟩ ⟨3603794,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10147 {P : Nat → Prop} (L : Laws P) : AtRow P 515902 746496 :=
  makeRow L 515902 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨1675304,0⟩ ⟨4488529,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10148 {P : Nat → Prop} (L : Laws P) : AtRow P 101182 746496 :=
  makeRow L 101182 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨389422,0⟩ ⟨2009313,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10149 {P : Nat → Prop} (L : Laws P) : AtRow P 350014 746496 :=
  makeRow L 350014 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨840985,0⟩ ⟨4163315,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10150 {P : Nat → Prop} (L : Laws P) : AtRow P 598846 746496 :=
  makeRow L 598846 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨1214035,0⟩ ⟨5108098,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10151 {P : Nat → Prop} (L : Laws P) : AtRow P 657982 746496 :=
  makeRow L 657982 746496
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨2000881,0⟩ ⟨5332631,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10152 {P : Nat → Prop} (L : Laws P) : AtRow P 77014 746496 :=
  makeRow L 77014 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H]
    ⟨246727,0⟩ ⟨1952026,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10153 {P : Nat → Prop} (L : Laws P) : AtRow P 740566 746496 :=
  makeRow L 740566 746496
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨2372491,0⟩ ⟨5287336,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10154 {P : Nat → Prop} (L : Laws P) : AtRow P 627526 746496 :=
  makeRow L 627526 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1431200,0⟩ ⟨4342591,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10155 {P : Nat → Prop} (L : Laws P) : AtRow P 46918 746496 :=
  makeRow L 46918 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨112733,0⟩ ⟨1785184,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10156 {P : Nat → Prop} (L : Laws P) : AtRow P 295750 746496 :=
  makeRow L 295750 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨674519,0⟩ ⟨2470511,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10157 {P : Nat → Prop} (L : Laws P) : AtRow P 544582 746496 :=
  makeRow L 544582 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1962713,0⟩ ⟨4590503,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10158 {P : Nat → Prop} (L : Laws P) : AtRow P 91846 746496 :=
  makeRow L 91846 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨255088,0⟩ ⟨2387312,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10159 {P : Nat → Prop} (L : Laws P) : AtRow P 589510 746496 :=
  makeRow L 589510 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H]
    ⟨1195108,0⟩ ⟨3562685,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10160 {P : Nat → Prop} (L : Laws P) : AtRow P 278470 746496 :=
  makeRow L 278470 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨803809,0⟩ ⟨2918753,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10161 {P : Nat → Prop} (L : Laws P) : AtRow P 527302 746496 :=
  makeRow L 527302 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨1425326,0⟩ ⟨3019375,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10162 {P : Nat → Prop} (L : Laws P) : AtRow P 154054 746496 :=
  makeRow L 154054 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨500267,0⟩ ⟨2134639,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10163 {P : Nat → Prop} (L : Laws P) : AtRow P 651718 746496 :=
  makeRow L 651718 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1587256,0⟩ ⟨3981635,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10164 {P : Nat → Prop} (L : Laws P) : AtRow P 192934 746496 :=
  makeRow L 192934 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨695351,0⟩ ⟨2675176,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10165 {P : Nat → Prop} (L : Laws P) : AtRow P 109990 746496 :=
  makeRow L 109990 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.O,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨352369,0⟩ ⟨1353461,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10166 {P : Nat → Prop} (L : Laws P) : AtRow P 607654 746496 :=
  makeRow L 607654 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1946692,0⟩ ⟨3856156,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10167 {P : Nat → Prop} (L : Laws P) : AtRow P 99622 746496 :=
  makeRow L 99622 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨319154,0⟩ ⟨3212607,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10168 {P : Nat → Prop} (L : Laws P) : AtRow P 248230 746496 :=
  makeRow L 248230 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.I,.R,.H]
    ⟨503236,0⟩ ⟨785957,589824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10169 {P : Nat → Prop} (L : Laws P) : AtRow P 745894 746496 :=
  makeRow L 745894 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨2870710,0⟩ ⟨5036819,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10170 {P : Nat → Prop} (L : Laws P) : AtRow P 73126 746496 :=
  makeRow L 73126 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨234271,0⟩ ⟨1457107,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10171 {P : Nat → Prop} (L : Laws P) : AtRow P 321958 746496 :=
  makeRow L 321958 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H]
    ⟨1160362,0⟩ ⟨2532634,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10172 {P : Nat → Prop} (L : Laws P) : AtRow P 487846 746496 :=
  makeRow L 487846 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1758233,0⟩ ⟨3703029,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10173 {P : Nat → Prop} (L : Laws P) : AtRow P 470854 746496 :=
  makeRow L 470854 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1431838,0⟩ ⟨1923715,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10174 {P : Nat → Prop} (L : Laws P) : AtRow P 719686 746496 :=
  makeRow L 719686 746496
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨2462083,0⟩ ⟨3909821,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10175 {P : Nat → Prop} (L : Laws P) : AtRow P 229798 746496 :=
  makeRow L 229798 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨465869,0⟩ ⟨3706869,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10176 {P : Nat → Prop} (L : Laws P) : AtRow P 478630 746496 :=
  makeRow L 478630 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨1533349,0⟩ ⟨3488740,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10177 {P : Nat → Prop} (L : Laws P) : AtRow P 727462 746496 :=
  makeRow L 727462 746496
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1747883,0⟩ ⟨2329219,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10178 {P : Nat → Prop} (L : Laws P) : AtRow P 66025 746496 :=
  makeRow L 66025 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.D,.I,.I,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨150586,0⟩ ⟨1444483,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10179 {P : Nat → Prop} (L : Laws P) : AtRow P 563689 746496 :=
  makeRow L 563689 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.I,.I,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    ⟨1354384,0⟩ ⟨4421878,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10180 {P : Nat → Prop} (L : Laws P) : AtRow P 276697 746496 :=
  makeRow L 276697 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨709948,0⟩ ⟨2046388,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10181 {P : Nat → Prop} (L : Laws P) : AtRow P 525529 746496 :=
  makeRow L 525529 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨1214929,0⟩ ⟨4522759,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10182 {P : Nat → Prop} (L : Laws P) : AtRow P 193753 746496 :=
  makeRow L 193753 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨662842,0⟩ ⟨1671555,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10183 {P : Nat → Prop} (L : Laws P) : AtRow P 442585 746496 :=
  makeRow L 442585 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1616872,0⟩ ⟨2113923,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10184 {P : Nat → Prop} (L : Laws P) : AtRow P 359641 746496 :=
  makeRow L 359641 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨1038110,0⟩ ⟨2212276,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10185 {P : Nat → Prop} (L : Laws P) : AtRow P 608473 746496 :=
  makeRow L 608473 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H]
    [.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨1850327,0⟩ ⟨3858488,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10186 {P : Nat → Prop} (L : Laws P) : AtRow P 287065 746496 :=
  makeRow L 287065 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1034605,0⟩ ⟨1837443,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10187 {P : Nat → Prop} (L : Laws P) : AtRow P 535897 746496 :=
  makeRow L 535897 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1393760,0⟩ ⟨2279811,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10188 {P : Nat → Prop} (L : Laws P) : AtRow P 618841 746496 :=
  makeRow L 618841 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨1486898,0⟩ ⟨4854535,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10189 {P : Nat → Prop} (L : Laws P) : AtRow P 572185 746496 :=
  makeRow L 572185 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨1488137,0⟩ ⟨4688647,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10190 {P : Nat → Prop} (L : Laws P) : AtRow P 198937 746496 :=
  makeRow L 198937 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.I,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨716986,0⟩ ⟨3361543,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10191 {P : Nat → Prop} (L : Laws P) : AtRow P 613657 746496 :=
  makeRow L 613657 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1494559,0⟩ ⟨2418051,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10192 {P : Nat → Prop} (L : Laws P) : AtRow P 240409 746496 :=
  makeRow L 240409 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨693946,0⟩ ⟨1754499,1327104⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10193 {P : Nat → Prop} (L : Laws P) : AtRow P 32185 746496 :=
  makeRow L 32185 746496
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨64508,0⟩ ⟨2217418,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10194 {P : Nat → Prop} (L : Laws P) : AtRow P 405433 746496 :=
  makeRow L 405433 746496
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    ⟨1298854,0⟩ ⟨3280300,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10195 {P : Nat → Prop} (L : Laws P) : AtRow P 40657 746496 :=
  makeRow L 40657 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨130253,0⟩ ⟨2361461,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10196 {P : Nat → Prop} (L : Laws P) : AtRow P 289489 746496 :=
  makeRow L 289489 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨695561,0⟩ ⟨2950131,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10197 {P : Nat → Prop} (L : Laws P) : AtRow P 538321 746496 :=
  makeRow L 538321 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨1724576,0⟩ ⟨3426181,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10198 {P : Nat → Prop} (L : Laws P) : AtRow P 165073 746496 :=
  makeRow L 165073 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨564727,0⟩ ⟨2430853,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10199 {P : Nat → Prop} (L : Laws P) : AtRow P 413905 746496 :=
  makeRow L 413905 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H]
    [.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨1491745,0⟩ ⟨3481205,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10200 {P : Nat → Prop} (L : Laws P) : AtRow P 662737 746496 :=
  makeRow L 662737 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H]
    [.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I]
    ⟨1700444,0⟩ ⟨4013013,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10201 {P : Nat → Prop} (L : Laws P) : AtRow P 372433 746496 :=
  makeRow L 372433 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨1193135,0⟩ ⟨3356789,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10202 {P : Nat → Prop} (L : Laws P) : AtRow P 621265 746496 :=
  makeRow L 621265 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨2239084,0⟩ ⟨3894915,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10203 {P : Nat → Prop} (L : Laws P) : AtRow P 248017 746496 :=
  makeRow L 248017 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨848482,0⟩ ⟨2832033,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10204 {P : Nat → Prop} (L : Laws P) : AtRow P 745681 746496 :=
  makeRow L 745681 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.D,.I,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H]
    ⟨1791658,0⟩ ⟨4476533,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10205 {P : Nat → Prop} (L : Laws P) : AtRow P 42457 746496 :=
  makeRow L 42457 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨137876,0⟩ ⟨2995559,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10206 {P : Nat → Prop} (L : Laws P) : AtRow P 291289 746496 :=
  makeRow L 291289 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H]
    [.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H]
    ⟨885793,0⟩ ⟨3113357,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10207 {P : Nat → Prop} (L : Laws P) : AtRow P 540121 746496 :=
  makeRow L 540121 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨1946635,0⟩ ⟨2894890,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10208 {P : Nat → Prop} (L : Laws P) : AtRow P 166873 746496 :=
  makeRow L 166873 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H]
    [.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    ⟨541894,0⟩ ⟨2055082,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10209 {P : Nat → Prop} (L : Laws P) : AtRow P 415705 746496 :=
  makeRow L 415705 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I]
    ⟨1441553,0⟩ ⟨4412735,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10210 {P : Nat → Prop} (L : Laws P) : AtRow P 664537 746496 :=
  makeRow L 664537 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.D,.I,.D,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H]
    ⟨1438646,0⟩ ⟨4233101,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10211 {P : Nat → Prop} (L : Laws P) : AtRow P 280345 746496 :=
  makeRow L 280345 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨568342,0⟩ ⟨3465592,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10212 {P : Nat → Prop} (L : Laws P) : AtRow P 653593 746496 :=
  makeRow L 653593 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.D,.I,.I,.D,.D,.I,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨1570397,0⟩ ⟨4725304,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10213 {P : Nat → Prop} (L : Laws P) : AtRow P 252697 746496 :=
  makeRow L 252697 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨729416,0⟩ ⟨3372279,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10214 {P : Nat → Prop} (L : Laws P) : AtRow P 501529 746496 :=
  makeRow L 501529 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1807547,0⟩ ⟨1972189,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10215 {P : Nat → Prop} (L : Laws P) : AtRow P 86809 746496 :=
  makeRow L 86809 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.D,.D,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I]
    ⟨237854,0⟩ ⟨2222149,1990656⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10216 {P : Nat → Prop} (L : Laws P) : AtRow P 335641 746496 :=
  makeRow L 335641 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨1089938,0⟩ ⟨2739161,1889568⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10217 {P : Nat → Prop} (L : Laws P) : AtRow P 584473 746496 :=
  makeRow L 584473 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H]
    [.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨2249452,0⟩ ⟨3992909,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10218 {P : Nat → Prop} (L : Laws P) : AtRow P 211225 746496 :=
  makeRow L 211225 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.D,.I,.D,.D,.D,.I,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.R,.H]
    ⟨507515,0⟩ ⟨2873165,2239488⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10219 {P : Nat → Prop} (L : Laws P) : AtRow P 460057 746496 :=
  makeRow L 460057 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1770616,0⟩ ⟨2859979,1769472⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10220 {P : Nat → Prop} (L : Laws P) : AtRow P 708889 746496 :=
  makeRow L 708889 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨2554886,0⟩ ⟨3683945,1889568⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10221 {P : Nat → Prop} (L : Laws P) : AtRow P 190489 746496 :=
  makeRow L 190489 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H]
    [.D,.D,.D,.I,.D,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨686539,0⟩ ⟨2668213,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10222 {P : Nat → Prop} (L : Laws P) : AtRow P 439321 746496 :=
  makeRow L 439321 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨1407418,0⟩ ⟨4002135,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10223 {P : Nat → Prop} (L : Laws P) : AtRow P 688153 746496 :=
  makeRow L 688153 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.I,.D,.I,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨1814164,0⟩ ⟨2267101,1179648⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10224 {P : Nat → Prop} (L : Laws P) : AtRow P 400401 746496 :=
  makeRow L 400401 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1369795,0⟩ ⟨3265971,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10225 {P : Nat → Prop} (L : Laws P) : AtRow P 171729 746496 :=
  makeRow L 171729 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨550157,0⟩ ⟨3486389,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10226 {P : Nat → Prop} (L : Laws P) : AtRow P 420561 746496 :=
  makeRow L 420561 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.D,.D,.D,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1010489,0⟩ ⟨4149539,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10227 {P : Nat → Prop} (L : Laws P) : AtRow P 669393 746496 :=
  makeRow L 669393 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨2144480,0⟩ ⟨4031967,2125764⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10228 {P : Nat → Prop} (L : Laws P) : AtRow P 88785 746496 :=
  makeRow L 88785 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H]
    ⟨292253,0⟩ ⟨2819077,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10229 {P : Nat → Prop} (L : Laws P) : AtRow P 586449 746496 :=
  makeRow L 586449 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.D,.I,.R,.H]
    ⟨1904393,0⟩ ⟨5061029,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10230 {P : Nat → Prop} (L : Laws P) : AtRow P 74769 746496 :=
  makeRow L 74769 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.D,.I,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H,.H,.H]
    ⟨255793,0⟩ ⟨1847848,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10231 {P : Nat → Prop} (L : Laws P) : AtRow P 323601 746496 :=
  makeRow L 323601 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨984052,0⟩ ⟨3804793,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10232 {P : Nat → Prop} (L : Laws P) : AtRow P 572433 746496 :=
  makeRow L 572433 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I]
    ⟨1858879,0⟩ ⟨4689529,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10233 {P : Nat → Prop} (L : Laws P) : AtRow P 240657 746496 :=
  makeRow L 240657 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨825026,0⟩ ⟨1316205,995328⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10234 {P : Nat → Prop} (L : Laws P) : AtRow P 11985 746496 :=
  makeRow L 11985 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨38399,0⟩ ⟨2696825,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10235 {P : Nat → Prop} (L : Laws P) : AtRow P 260817 746496 :=
  makeRow L 260817 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨940006,0⟩ ⟨3824645,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10236 {P : Nat → Prop} (L : Laws P) : AtRow P 509649 746496 :=
  makeRow L 509649 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨1632722,0⟩ ⟨4466297,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10237 {P : Nat → Prop} (L : Laws P) : AtRow P 136401 746496 :=
  makeRow L 136401 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H]
    ⟨349979,0⟩ ⟨3139193,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10238 {P : Nat → Prop} (L : Laws P) : AtRow P 385233 746496 :=
  makeRow L 385233 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.D,.I,.D,.I,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨925606,0⟩ ⟨4023929,2654208⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10239 {P : Nat → Prop} (L : Laws P) : AtRow P 634065 746496 :=
  makeRow L 634065 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.D,.D,.I,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨2316394,0⟩ ⟨5241821,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10240 {P : Nat → Prop} (L : Laws P) : AtRow P 535569 746496 :=
  makeRow L 535569 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨1374158,0⟩ ⟨1709421,995328⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10241 {P : Nat → Prop} (L : Laws P) : AtRow P 162321 746496 :=
  makeRow L 162321 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨585020,0⟩ ⟨1211757,995328⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10242 {P : Nat → Prop} (L : Laws P) : AtRow P 79377 746496 :=
  makeRow L 79377 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H]
    ⟨254297,0⟩ ⟨2787325,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10243 {P : Nat → Prop} (L : Laws P) : AtRow P 328209 746496 :=
  makeRow L 328209 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨788594,0⟩ ⟨2149412,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10244 {P : Nat → Prop} (L : Laws P) : AtRow P 577041 746496 :=
  makeRow L 577041 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨1848620,0⟩ ⟨5025308,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10245 {P : Nat → Prop} (L : Laws P) : AtRow P 203793 746496 :=
  makeRow L 203793 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.D,.I,.D,.D,.I,.D,.I,.D,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H]
    ⟨588254,0⟩ ⟨3608132,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10246 {P : Nat → Prop} (L : Laws P) : AtRow P 452625 746496 :=
  makeRow L 452625 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.D,.D,.D,.D,.D,.I,.D,.I,.D,.I,.I,.D,.D,.I,.I,.I,.D,.I,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.H]
    ⟨1223471,0⟩ ⟨4047037,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10247 {P : Nat → Prop} (L : Laws P) : AtRow P 701457 746496 :=
  makeRow L 701457 746496
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨2528101,0⟩ ⟨2895908,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10248 {P : Nat → Prop} (L : Laws P) : AtRow P 273129 746496 :=
  makeRow L 273129 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨622928,0⟩ ⟨1359501,995328⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10249 {P : Nat → Prop} (L : Laws P) : AtRow P 439017 746496 :=
  makeRow L 439017 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.I,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨1186688,0⟩ ⟨2371028,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10250 {P : Nat → Prop} (L : Laws P) : AtRow P 100329 746496 :=
  makeRow L 100329 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨321419,0⟩ ⟨1693652,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10251 {P : Nat → Prop} (L : Laws P) : AtRow P 349161 746496 :=
  makeRow L 349161 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1133843,0⟩ ⟨2773384,1889568⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10252 {P : Nat → Prop} (L : Laws P) : AtRow P 473577 746496 :=
  makeRow L 473577 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨1137871,0⟩ ⟨2440148,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10253 {P : Nat → Prop} (L : Laws P) : AtRow P 722409 746496 :=
  makeRow L 722409 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1952710,0⟩ ⟨3718168,1889568⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10254 {P : Nat → Prop} (L : Laws P) : AtRow P 162537 746496 :=
  makeRow L 162537 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨439349,0⟩ ⟨2300992,1889568⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10255 {P : Nat → Prop} (L : Laws P) : AtRow P 660201 746496 :=
  makeRow L 660201 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨2379412,0⟩ ⟨2813396,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10256 {P : Nat → Prop} (L : Laws P) : AtRow P 245481 746496 :=
  makeRow L 245481 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.D,.D,.D,.D,.D,.D,.I,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H]
    ⟨786430,0⟩ ⟨2510944,1889568⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10257 {P : Nat → Prop} (L : Laws P) : AtRow P 494313 746496 :=
  makeRow L 494313 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I,.I]
    ⟨1902457,0⟩ ⟨4711199,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10258 {P : Nat → Prop} (L : Laws P) : AtRow P 115881 746496 :=
  makeRow L 115881 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨417647,0⟩ ⟨2182894,1889568⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10259 {P : Nat → Prop} (L : Laws P) : AtRow P 613545 746496 :=
  makeRow L 613545 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨2272012,0⟩ ⟨2720084,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10260 {P : Nat → Prop} (L : Laws P) : AtRow P 240297 746496 :=
  makeRow L 240297 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨877867,0⟩ ⟨1973588,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10261 {P : Nat → Prop} (L : Laws P) : AtRow P 489129 746496 :=
  makeRow L 489129 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.I,.I,.I,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H]
    ⟨1005136,0⟩ ⟨3127678,1889568⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10262 {P : Nat → Prop} (L : Laws P) : AtRow P 208617 746496 :=
  makeRow L 208617 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨668332,0⟩ ⟨3018631,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10263 {P : Nat → Prop} (L : Laws P) : AtRow P 706281 746496 :=
  makeRow L 706281 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨2262655,0⟩ ⟨3268750,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10264 {P : Nat → Prop} (L : Laws P) : AtRow P 21993 746496 :=
  makeRow L 21993 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨75244,0⟩ ⟨2428807,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10265 {P : Nat → Prop} (L : Laws P) : AtRow P 519657 746496 :=
  makeRow L 519657 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨1898435,0⟩ ⟨2848846,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10266 {P : Nat → Prop} (L : Laws P) : AtRow P 146409 746496 :=
  makeRow L 146409 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.D,.D,.I,.D,.I,.D,.I,.D,.D,.I,.D,.D,.I,.D,.G,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.D,.I,.D,.D,.I,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H]
    ⟨527672,0⟩ ⟨2009038,1679616⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10267 {P : Nat → Prop} (L : Laws P) : AtRow P 395241 746496 :=
  makeRow L 395241 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.D,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨1266203,0⟩ ⟨3608455,2359296⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10268 {P : Nat → Prop} (L : Laws P) : AtRow P 229353 746496 :=
  makeRow L 229353 746496
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.D,.D,.D,.D,.D,.D,.I,.D,.I,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H]
    ⟨734762,0⟩ ⟨3705181,2834352⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10269 {P : Nat → Prop} (L : Laws P) : AtRow P 159513 746496 :=
  makeRow L 159513 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.D,.D,.D,.D,.I,.D,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H]
    ⟨613919,0⟩ ⟨1812020,1492992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10270 {P : Nat → Prop} (L : Laws P) : AtRow P 657177 746496 :=
  makeRow L 657177 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.D,.D,.I,.I,.D,.D,.I,.D,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I]
    ⟨1998433,0⟩ ⟨4737399,2519424⟩ (by decide) (by decide) (by decide) (by decide)

theorem l10271 {P : Nat → Prop} (L : Laws P) : AtRow P 214809 746496 :=
  makeRow L 214809 746496
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.D,.D,.D,.D,.D,.D,.D,.I,.D,.D,.I,.D,.D,.D,.D,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I]
    ⟨558677,0⟩ ⟨1281741,995328⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
