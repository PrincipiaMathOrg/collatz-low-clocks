import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l00192 {P : Nat → Prop} (L : Laws P) : AtRow P 91 3456 :=
  makeRow L 91 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨262,0⟩ ⟨13471,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00193 {P : Nat → Prop} (L : Laws P) : AtRow P 1243 3456 :=
  makeRow L 1243 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨2657,0⟩ ⟨17845,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00194 {P : Nat → Prop} (L : Laws P) : AtRow P 2395 3456 :=
  makeRow L 2395 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨6823,0⟩ ⟨22219,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00195 {P : Nat → Prop} (L : Laws P) : AtRow P 283 3456 :=
  makeRow L 283 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨910,0⟩ ⟨14199,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00196 {P : Nat → Prop} (L : Laws P) : AtRow P 2011 3456 :=
  makeRow L 2011 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨6446,0⟩ ⟨20761,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00197 {P : Nat → Prop} (L : Laws P) : AtRow P 3163 3456 :=
  makeRow L 3163 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨9010,0⟩ ⟨25135,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00198 {P : Nat → Prop} (L : Laws P) : AtRow P 859 3456 :=
  makeRow L 859 3456
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨2449,0⟩ ⟨16387,13122⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00199 {P : Nat → Prop} (L : Laws P) : AtRow P 318 10368 :=
  makeRow L 318 10368
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨767,0⟩ ⟨33775,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00200 {P : Nat → Prop} (L : Laws P) : AtRow P 5502 10368 :=
  makeRow L 5502 10368
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨15671,0⟩ ⟨50159,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00201 {P : Nat → Prop} (L : Laws P) : AtRow P 8742 10368 :=
  makeRow L 8742 10368
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨18673,0⟩ ⟨60399,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00202 {P : Nat → Prop} (L : Laws P) : AtRow P 966 10368 :=
  makeRow L 966 10368
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨2206,0⟩ ⟨35823,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00203 {P : Nat → Prop} (L : Laws P) : AtRow P 6150 10368 :=
  makeRow L 6150 10368
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨14029,0⟩ ⟨52207,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00204 {P : Nat → Prop} (L : Laws P) : AtRow P 7446 10368 :=
  makeRow L 7446 10368
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨16985,0⟩ ⟨56303,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00205 {P : Nat → Prop} (L : Laws P) : AtRow P 2262 10368 :=
  makeRow L 2262 10368
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨5438,0⟩ ⟨39919,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00206 {P : Nat → Prop} (L : Laws P) : AtRow P 22 10368 :=
  makeRow L 22 10368
    [.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨61,0⟩ ⟨32839,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00207 {P : Nat → Prop} (L : Laws P) : AtRow P 5206 10368 :=
  makeRow L 5206 10368
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨14828,0⟩ ⟨49223,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00208 {P : Nat → Prop} (L : Laws P) : AtRow P 3910 10368 :=
  makeRow L 3910 10368
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨14096,0⟩ ⟨45127,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00209 {P : Nat → Prop} (L : Laws P) : AtRow P 9094 10368 :=
  makeRow L 9094 10368
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨21853,0⟩ ⟨61511,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00210 {P : Nat → Prop} (L : Laws P) : AtRow P 1318 10368 :=
  makeRow L 1318 10368
    [.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨4226,0⟩ ⟨36935,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00211 {P : Nat → Prop} (L : Laws P) : AtRow P 5062 10368 :=
  makeRow L 5062 10368
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I,.D,.I,.I,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨12991,0⟩ ⟨30861,20736⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00212 {P : Nat → Prop} (L : Laws P) : AtRow P 4414 10368 :=
  makeRow L 4414 10368
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨15913,0⟩ ⟨49891,34992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00213 {P : Nat → Prop} (L : Laws P) : AtRow P 9598 10368 :=
  makeRow L 9598 10368
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.I]
    ⟨27335,0⟩ ⟨67387,34992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00214 {P : Nat → Prop} (L : Laws P) : AtRow P 8446 10368 :=
  makeRow L 8446 10368
    [.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨18041,0⟩ ⟨59463,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00215 {P : Nat → Prop} (L : Laws P) : AtRow P 3262 10368 :=
  makeRow L 3262 10368
    [.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨10454,0⟩ ⟨43079,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00216 {P : Nat → Prop} (L : Laws P) : AtRow P 4753 10368 :=
  makeRow L 4753 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨13538,0⟩ ⟨53767,36864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00217 {P : Nat → Prop} (L : Laws P) : AtRow P 9937 10368 :=
  makeRow L 9937 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨31838,0⟩ ⟨72199,36864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00218 {P : Nat → Prop} (L : Laws P) : AtRow P 1513 10368 :=
  makeRow L 1513 10368
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨4093,0⟩ ⟨42247,36864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00219 {P : Nat → Prop} (L : Laws P) : AtRow P 6697 10368 :=
  makeRow L 6697 10368
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.O,.D,.D,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨20369,0⟩ ⟨60679,36864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00220 {P : Nat → Prop} (L : Laws P) : AtRow P 7993 10368 :=
  makeRow L 7993 10368
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨25610,0⟩ ⟨65287,36864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00221 {P : Nat → Prop} (L : Laws P) : AtRow P 913 10368 :=
  makeRow L 913 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨2603,0⟩ ⟨35655,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00222 {P : Nat → Prop} (L : Laws P) : AtRow P 6097 10368 :=
  makeRow L 6097 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨13024,0⟩ ⟨52039,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00223 {P : Nat → Prop} (L : Laws P) : AtRow P 2065 10368 :=
  makeRow L 2065 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.O,.H,.H,.I]
    ⟨7447,0⟩ ⟨47209,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00224 {P : Nat → Prop} (L : Laws P) : AtRow P 5305 10368 :=
  makeRow L 5305 10368
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨12749,0⟩ ⟨26449,17496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00225 {P : Nat → Prop} (L : Laws P) : AtRow P 7897 10368 :=
  makeRow L 7897 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨21349,0⟩ ⟨30823,17496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00226 {P : Nat → Prop} (L : Laws P) : AtRow P 2713 10368 :=
  makeRow L 2713 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨8695,0⟩ ⟨22075,17496⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00227 {P : Nat → Prop} (L : Laws P) : AtRow P 4153 10368 :=
  makeRow L 4153 10368
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨8872,0⟩ ⟨45895,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00228 {P : Nat → Prop} (L : Laws P) : AtRow P 1561 10368 :=
  makeRow L 1561 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨5630,0⟩ ⟨37703,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00229 {P : Nat → Prop} (L : Laws P) : AtRow P 6745 10368 :=
  makeRow L 6745 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨15386,0⟩ ⟨54087,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00230 {P : Nat → Prop} (L : Laws P) : AtRow P 8041 10368 :=
  makeRow L 8041 10368
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨22901,0⟩ ⟨58183,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00231 {P : Nat → Prop} (L : Laws P) : AtRow P 2857 10368 :=
  makeRow L 2857 10368
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨10301,0⟩ ⟨41799,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00232 {P : Nat → Prop} (L : Laws P) : AtRow P 6993 10368 :=
  makeRow L 6993 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨16805,0⟩ ⟨58597,34992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00233 {P : Nat → Prop} (L : Laws P) : AtRow P 1809 10368 :=
  makeRow L 1809 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.D,.D,.I,.D,.G,.I,.I,.O,.D,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I]
    ⟨3866,0⟩ ⟨41101,34992⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00234 {P : Nat → Prop} (L : Laws P) : AtRow P 465 10368 :=
  makeRow L 465 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨1064,0⟩ ⟨14445,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00235 {P : Nat → Prop} (L : Laws P) : AtRow P 5649 10368 :=
  makeRow L 5649 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨18101,0⟩ ⟨21357,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00236 {P : Nat → Prop} (L : Laws P) : AtRow P 7593 10368 :=
  makeRow L 7593 10368
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨16219,0⟩ ⟨23949,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00237 {P : Nat → Prop} (L : Laws P) : AtRow P 2409 10368 :=
  makeRow L 2409 10368
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨6863,0⟩ ⟨17037,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00238 {P : Nat → Prop} (L : Laws P) : AtRow P 1113 10368 :=
  makeRow L 1113 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨3569,0⟩ ⟨15309,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00239 {P : Nat → Prop} (L : Laws P) : AtRow P 6297 10368 :=
  makeRow L 6297 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨13451,0⟩ ⟨22221,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00240 {P : Nat → Prop} (L : Laws P) : AtRow P 3801 10368 :=
  makeRow L 3801 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨13703,0⟩ ⟨44783,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00241 {P : Nat → Prop} (L : Laws P) : AtRow P 8985 10368 :=
  makeRow L 8985 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨35057,0⟩ ⟨61167,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00242 {P : Nat → Prop} (L : Laws P) : AtRow P 1209 10368 :=
  makeRow L 1209 10368
    [.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨4141,0⟩ ⟨36591,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00243 {P : Nat → Prop} (L : Laws P) : AtRow P 5097 10368 :=
  makeRow L 5097 10368
    [.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨13781,0⟩ ⟨48879,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00244 {P : Nat → Prop} (L : Laws P) : AtRow P 10281 10368 :=
  makeRow L 10281 10368
    [.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨35176,0⟩ ⟨65263,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00245 {P : Nat → Prop} (L : Laws P) : AtRow P 273 10368 :=
  makeRow L 273 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨659,0⟩ ⟨18919,18432⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00246 {P : Nat → Prop} (L : Laws P) : AtRow P 5457 10368 :=
  makeRow L 5457 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.H,.O,.H,.O,.O,.D,.D,.I,.O,.D,.D,.I,.D,.I,.D,.I,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I]
    ⟨18673,0⟩ ⟨28135,18432⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00247 {P : Nat → Prop} (L : Laws P) : AtRow P 8337 10368 :=
  makeRow L 8337 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨23744,0⟩ ⟨59119,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00248 {P : Nat → Prop} (L : Laws P) : AtRow P 3153 10368 :=
  makeRow L 3153 10368
    [.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H]
    [.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨11368,0⟩ ⟨42735,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00249 {P : Nat → Prop} (L : Laws P) : AtRow P 75 10368 :=
  makeRow L 75 10368
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨244,0⟩ ⟨33007,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00250 {P : Nat → Prop} (L : Laws P) : AtRow P 5259 10368 :=
  makeRow L 5259 10368
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨18958,0⟩ ⟨49391,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00251 {P : Nat → Prop} (L : Laws P) : AtRow P 3963 10368 :=
  makeRow L 3963 10368
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨14287,0⟩ ⟨45295,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00252 {P : Nat → Prop} (L : Laws P) : AtRow P 9147 10368 :=
  makeRow L 9147 10368
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨19805,0⟩ ⟨61679,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00253 {P : Nat → Prop} (L : Laws P) : AtRow P 6555 10368 :=
  makeRow L 6555 10368
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨14002,0⟩ ⟨53487,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00254 {P : Nat → Prop} (L : Laws P) : AtRow P 3867 10368 :=
  makeRow L 3867 10368
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨14132,0⟩ ⟨18981,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00255 {P : Nat → Prop} (L : Laws P) : AtRow P 1275 10368 :=
  makeRow L 1275 10368
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨4088,0⟩ ⟨15525,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00256 {P : Nat → Prop} (L : Laws P) : AtRow P 7755 10368 :=
  makeRow L 7755 10368
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨16565,0⟩ ⟨24165,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00257 {P : Nat → Prop} (L : Laws P) : AtRow P 2571 10368 :=
  makeRow L 2571 10368
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨8240,0⟩ ⟨17253,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00258 {P : Nat → Prop} (L : Laws P) : AtRow P 303 10368 :=
  makeRow L 303 10368
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨974,0⟩ ⟨14229,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00259 {P : Nat → Prop} (L : Laws P) : AtRow P 5487 10368 :=
  makeRow L 5487 10368
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨18775,0⟩ ⟨21141,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00260 {P : Nat → Prop} (L : Laws P) : AtRow P 1599 10368 :=
  makeRow L 1599 10368
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨4325,0⟩ ⟨15957,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00261 {P : Nat → Prop} (L : Laws P) : AtRow P 6783 10368 :=
  makeRow L 6783 10368
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨25465,0⟩ ⟨22869,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00262 {P : Nat → Prop} (L : Laws P) : AtRow P 7431 10368 :=
  makeRow L 7431 10368
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨15067,0⟩ ⟨23733,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00263 {P : Nat → Prop} (L : Laws P) : AtRow P 4839 10368 :=
  makeRow L 4839 10368
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨10337,0⟩ ⟨20277,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00264 {P : Nat → Prop} (L : Laws P) : AtRow P 10023 10368 :=
  makeRow L 10023 10368
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.D,.D,.I,.O,.D,.D,.I,.O,.D,.D,.I,.I,.D,.I,.R,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I]
    ⟨25720,0⟩ ⟨27189,13824⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00265 {P : Nat → Prop} (L : Laws P) : AtRow P 7527 10368 :=
  makeRow L 7527 10368
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨25754,0⟩ ⟨56559,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00266 {P : Nat → Prop} (L : Laws P) : AtRow P 2343 10368 :=
  makeRow L 2343 10368
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨5632,0⟩ ⟨40175,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00267 {P : Nat → Prop} (L : Laws P) : AtRow P 10119 10368 :=
  makeRow L 10119 10368
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨30775,0⟩ ⟨64751,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00268 {P : Nat → Prop} (L : Laws P) : AtRow P 8175 10368 :=
  makeRow L 8175 10368
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨29467,0⟩ ⟨58607,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00269 {P : Nat → Prop} (L : Laws P) : AtRow P 2991 10368 :=
  makeRow L 2991 10368
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨7189,0⟩ ⟨42223,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00270 {P : Nat → Prop} (L : Laws P) : AtRow P 1695 10368 :=
  makeRow L 1695 10368
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H]
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.D,.D,.I,.I,.I,.I,.I,.I,.I,.I,.D,.I,.I,.I,.I]
    ⟨4075,0⟩ ⟨38127,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00271 {P : Nat → Prop} (L : Laws P) : AtRow P 7231 10368 :=
  makeRow L 7231 10368
    [.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨26065,0⟩ ⟨55623,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00272 {P : Nat → Prop} (L : Laws P) : AtRow P 2047 10368 :=
  makeRow L 2047 10368
    [.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨7102,0⟩ ⟨39239,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00273 {P : Nat → Prop} (L : Laws P) : AtRow P 4639 10368 :=
  makeRow L 4639 10368
    [.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨16723,0⟩ ⟨47431,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00274 {P : Nat → Prop} (L : Laws P) : AtRow P 751 10368 :=
  makeRow L 751 10368
    [.O,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨2287,0⟩ ⟨35143,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00275 {P : Nat → Prop} (L : Laws P) : AtRow P 5935 10368 :=
  makeRow L 5935 10368
    [.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨21394,0⟩ ⟨51527,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00276 {P : Nat → Prop} (L : Laws P) : AtRow P 103 10368 :=
  makeRow L 103 10368
    [.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨250,0⟩ ⟨33095,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00277 {P : Nat → Prop} (L : Laws P) : AtRow P 5287 10368 :=
  makeRow L 5287 10368
    [.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨14294,0⟩ ⟨49479,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00278 {P : Nat → Prop} (L : Laws P) : AtRow P 2695 10368 :=
  makeRow L 2695 10368
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨5758,0⟩ ⟨41287,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00279 {P : Nat → Prop} (L : Laws P) : AtRow P 8203 10368 :=
  makeRow L 8203 10368
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨22480,0⟩ ⟨58695,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00280 {P : Nat → Prop} (L : Laws P) : AtRow P 3019 10368 :=
  makeRow L 3019 10368
    [.O,.O,.O,.O,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨8600,0⟩ ⟨42311,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00281 {P : Nat → Prop} (L : Laws P) : AtRow P 9499 10368 :=
  makeRow L 9499 10368
    [.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨22826,0⟩ ⟨62791,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00282 {P : Nat → Prop} (L : Laws P) : AtRow P 1723 10368 :=
  makeRow L 1723 10368
    [.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨5243,0⟩ ⟨38215,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00283 {P : Nat → Prop} (L : Laws P) : AtRow P 6907 10368 :=
  makeRow L 6907 10368
    [.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H]
    [.D,.I,.D,.I,.I,.I]
    ⟨18673,0⟩ ⟨54599,32768⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00284 {P : Nat → Prop} (L : Laws P) : AtRow P 3462 10368 :=
  makeRow L 3462 10368
    [.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨8321,0⟩ ⟨35009,26244⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00285 {P : Nat → Prop} (L : Laws P) : AtRow P 8646 10368 :=
  makeRow L 8646 10368
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.D,.D,.I,.I,.I,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨22187,0⟩ ⟨48131,26244⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00286 {P : Nat → Prop} (L : Laws P) : AtRow P 9046 10368 :=
  makeRow L 9046 10368
    [.O,.O,.H,.O,.O,.O,.H,.O,.H,.H]
    [.D,.I,.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.O,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨25763,0⟩ ⟨73715,39366⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00287 {P : Nat → Prop} (L : Laws P) : AtRow P 4569 10368 :=
  makeRow L 4569 10368
    [.O,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H]
    [.O,.D,.D,.I,.D,.I,.O,.D,.D,.I,.D,.G,.O,.H,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.O,.H,.H,.I,.O,.H,.H,.I,.O,.H,.H,.I]
    ⟨11726,0⟩ ⟨37811,26244⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
