import Collatz.Community.Ledger.PrincipiaOneFamilyCore

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace PrincipiaOneFamily

theorem l00000 {P : Nat → Prop} (L : Laws P) : AtRow P 0 4 :=
  makeRow L 0 4
    [.O,.O,.H,.H]
    [.O,.O,.H,.H,.I]
    ⟨2,0⟩ ⟨7,6⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00001 {P : Nat → Prop} (L : Laws P) : AtRow P 2 12 :=
  makeRow L 2 12
    [.O,.O,.H,.O,.H]
    [.I]
    ⟨10,0⟩ ⟨39,32⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00002 {P : Nat → Prop} (L : Laws P) : AtRow P 5 12 :=
  makeRow L 5 12
    [.O,.O,.O,.H,.H]
    [.I]
    ⟨20,0⟩ ⟨47,32⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00003 {P : Nat → Prop} (L : Laws P) : AtRow P 11 12 :=
  makeRow L 11 12
    [.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H]
    [.I]
    ⟨46,0⟩ ⟨63,32⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00004 {P : Nat → Prop} (L : Laws P) : AtRow P 18 24 :=
  makeRow L 18 24
    [.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.H]
    ⟨64,0⟩ ⟨145,81⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00005 {P : Nat → Prop} (L : Laws P) : AtRow P 10 24 :=
  makeRow L 10 24
    [.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.H]
    ⟨37,0⟩ ⟨118,81⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00006 {P : Nat → Prop} (L : Laws P) : AtRow P 13 24 :=
  makeRow L 13 24
    [.O,.O,.O,.H,.H]
    [.O,.O,.O,.H,.H,.I]
    ⟨47,0⟩ ⟨85,54⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00007 {P : Nat → Prop} (L : Laws P) : AtRow P 21 24 :=
  makeRow L 21 24
    [.O,.O,.O,.H,.H]
    [.O,.O,.O,.H,.H,.I]
    ⟨74,0⟩ ⟨103,54⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00008 {P : Nat → Prop} (L : Laws P) : AtRow P 70 72 :=
  makeRow L 70 72
    [.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H]
    [.D,.I,.I]
    ⟨244,0⟩ ⟨507,256⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00009 {P : Nat → Prop} (L : Laws P) : AtRow P 25 72 :=
  makeRow L 25 72
    [.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H]
    [.D,.I,.I]
    ⟨61,0⟩ ⟨347,256⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00010 {P : Nat → Prop} (L : Laws P) : AtRow P 7 72 :=
  makeRow L 7 72
    [.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H]
    [.D,.I,.I]
    ⟨23,0⟩ ⟨283,256⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00011 {P : Nat → Prop} (L : Laws P) : AtRow P 43 72 :=
  makeRow L 43 72
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.D,.I,.I]
    ⟨167,0⟩ ⟨411,256⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00012 {P : Nat → Prop} (L : Laws P) : AtRow P 9 144 :=
  makeRow L 9 144
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.R]
    ⟨38,0⟩ ⟨154,144⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00013 {P : Nat → Prop} (L : Laws P) : AtRow P 3 144 :=
  makeRow L 3 144
    [.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.H,.I]
    ⟨10,0⟩ ⟨499,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00014 {P : Nat → Prop} (L : Laws P) : AtRow P 99 144 :=
  makeRow L 99 144
    [.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.H,.I]
    ⟨253,0⟩ ⟨823,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00015 {P : Nat → Prop} (L : Laws P) : AtRow P 51 144 :=
  makeRow L 51 144
    [.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.H,.I]
    ⟨167,0⟩ ⟨661,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00016 {P : Nat → Prop} (L : Laws P) : AtRow P 19 144 :=
  makeRow L 19 144
    [.O,.O,.O,.O,.H,.H,.O,.H]
    [.O,.O,.O,.O,.H,.H,.I]
    ⟨76,0⟩ ⟨553,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00017 {P : Nat → Prop} (L : Laws P) : AtRow P 67 144 :=
  makeRow L 67 144
    [.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.H,.H,.I]
    ⟨172,0⟩ ⟨715,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00018 {P : Nat → Prop} (L : Laws P) : AtRow P 78 288 :=
  makeRow L 78 288
    [.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨200,0⟩ ⟨619,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00019 {P : Nat → Prop} (L : Laws P) : AtRow P 174 288 :=
  makeRow L 174 288
    [.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨443,0⟩ ⟨781,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00020 {P : Nat → Prop} (L : Laws P) : AtRow P 270 288 :=
  makeRow L 270 288
    [.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨686,0⟩ ⟨943,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00021 {P : Nat → Prop} (L : Laws P) : AtRow P 238 288 :=
  makeRow L 238 288
    [.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨605,0⟩ ⟨889,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00022 {P : Nat → Prop} (L : Laws P) : AtRow P 46 288 :=
  makeRow L 46 288
    [.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨119,0⟩ ⟨565,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00023 {P : Nat → Prop} (L : Laws P) : AtRow P 1 288 :=
  makeRow L 1 288
    [.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨5,0⟩ ⟨489,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00024 {P : Nat → Prop} (L : Laws P) : AtRow P 193 288 :=
  makeRow L 193 288
    [.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨491,0⟩ ⟨813,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00025 {P : Nat → Prop} (L : Laws P) : AtRow P 225 288 :=
  makeRow L 225 288
    [.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨572,0⟩ ⟨867,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00026 {P : Nat → Prop} (L : Laws P) : AtRow P 33 288 :=
  makeRow L 33 288
    [.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨86,0⟩ ⟨543,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00027 {P : Nat → Prop} (L : Laws P) : AtRow P 129 288 :=
  makeRow L 129 288
    [.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨329,0⟩ ⟨705,486⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00028 {P : Nat → Prop} (L : Laws P) : AtRow P 87 288 :=
  makeRow L 87 288
    [.O,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨334,0⟩ ⟨1127,864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00029 {P : Nat → Prop} (L : Laws P) : AtRow P 183 288 :=
  makeRow L 183 288
    [.O,.O,.O,.O,.O,.H,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨524,0⟩ ⟨1415,864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00030 {P : Nat → Prop} (L : Laws P) : AtRow P 279 288 :=
  makeRow L 279 288
    [.O,.O,.O,.O,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨1063,0⟩ ⟨1703,864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00031 {P : Nat → Prop} (L : Laws P) : AtRow P 247 288 :=
  makeRow L 247 288
    [.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H]
    [.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨637,0⟩ ⟨1607,864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00032 {P : Nat → Prop} (L : Laws P) : AtRow P 55 288 :=
  makeRow L 55 288
    [.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.O,.H,.H,.I,.D,.I,.I,.I]
    ⟨122,0⟩ ⟨1031,864⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00033 {P : Nat → Prop} (L : Laws P) : AtRow P 1014 1728 :=
  makeRow L 1014 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨3854,0⟩ ⟨6943,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00034 {P : Nat → Prop} (L : Laws P) : AtRow P 438 1728 :=
  makeRow L 438 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨1667,0⟩ ⟨5485,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00035 {P : Nat → Prop} (L : Laws P) : AtRow P 1590 1728 :=
  makeRow L 1590 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨6041,0⟩ ⟨8401,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00036 {P : Nat → Prop} (L : Laws P) : AtRow P 222 1728 :=
  makeRow L 222 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨847,0⟩ ⟨7408,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00037 {P : Nat → Prop} (L : Laws P) : AtRow P 1374 1728 :=
  makeRow L 1374 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨5221,0⟩ ⟨11782,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00038 {P : Nat → Prop} (L : Laws P) : AtRow P 798 1728 :=
  makeRow L 798 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨3034,0⟩ ⟨9595,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00039 {P : Nat → Prop} (L : Laws P) : AtRow P 30 1728 :=
  makeRow L 30 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨118,0⟩ ⟨6679,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00040 {P : Nat → Prop} (L : Laws P) : AtRow P 1182 1728 :=
  makeRow L 1182 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨4492,0⟩ ⟨11053,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00041 {P : Nat → Prop} (L : Laws P) : AtRow P 606 1728 :=
  makeRow L 606 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨2305,0⟩ ⟨8866,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00042 {P : Nat → Prop} (L : Laws P) : AtRow P 246 1728 :=
  makeRow L 246 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨938,0⟩ ⟨4999,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00043 {P : Nat → Prop} (L : Laws P) : AtRow P 1398 1728 :=
  makeRow L 1398 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨5312,0⟩ ⟨7915,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00044 {P : Nat → Prop} (L : Laws P) : AtRow P 822 1728 :=
  makeRow L 822 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨3125,0⟩ ⟨6457,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00045 {P : Nat → Prop} (L : Laws P) : AtRow P 54 1728 :=
  makeRow L 54 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨209,0⟩ ⟨4513,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00046 {P : Nat → Prop} (L : Laws P) : AtRow P 1206 1728 :=
  makeRow L 1206 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨4583,0⟩ ⟨7429,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00047 {P : Nat → Prop} (L : Laws P) : AtRow P 630 1728 :=
  makeRow L 630 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨2396,0⟩ ⟨5971,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00048 {P : Nat → Prop} (L : Laws P) : AtRow P 990 1728 :=
  makeRow L 990 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨3763,0⟩ ⟨10324,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00049 {P : Nat → Prop} (L : Laws P) : AtRow P 414 1728 :=
  makeRow L 414 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨1576,0⟩ ⟨8137,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00050 {P : Nat → Prop} (L : Laws P) : AtRow P 1566 1728 :=
  makeRow L 1566 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨5950,0⟩ ⟨12511,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00051 {P : Nat → Prop} (L : Laws P) : AtRow P 886 1728 :=
  makeRow L 886 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨3368,0⟩ ⟨6619,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00052 {P : Nat → Prop} (L : Laws P) : AtRow P 310 1728 :=
  makeRow L 310 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨1181,0⟩ ⟨5161,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00053 {P : Nat → Prop} (L : Laws P) : AtRow P 1462 1728 :=
  makeRow L 1462 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨5555,0⟩ ⟨8077,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00054 {P : Nat → Prop} (L : Laws P) : AtRow P 94 1728 :=
  makeRow L 94 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨361,0⟩ ⟨6922,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00055 {P : Nat → Prop} (L : Laws P) : AtRow P 1246 1728 :=
  makeRow L 1246 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨4735,0⟩ ⟨11296,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00056 {P : Nat → Prop} (L : Laws P) : AtRow P 670 1728 :=
  makeRow L 670 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨2548,0⟩ ⟨9109,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00057 {P : Nat → Prop} (L : Laws P) : AtRow P 1054 1728 :=
  makeRow L 1054 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨4006,0⟩ ⟨10567,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00058 {P : Nat → Prop} (L : Laws P) : AtRow P 478 1728 :=
  makeRow L 478 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨1819,0⟩ ⟨8380,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00059 {P : Nat → Prop} (L : Laws P) : AtRow P 1630 1728 :=
  makeRow L 1630 1728
    [.O,.O,.H,.O,.O,.H,.O,.H]
    [.O,.O,.H,.O,.O,.H,.O,.H]
    ⟨6193,0⟩ ⟨12754,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00060 {P : Nat → Prop} (L : Laws P) : AtRow P 118 1728 :=
  makeRow L 118 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨452,0⟩ ⟨4675,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00061 {P : Nat → Prop} (L : Laws P) : AtRow P 1270 1728 :=
  makeRow L 1270 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨4826,0⟩ ⟨7591,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00062 {P : Nat → Prop} (L : Laws P) : AtRow P 694 1728 :=
  makeRow L 694 1728
    [.O,.O,.H,.O,.O,.O,.H,.H]
    [.O,.O,.H,.O,.O,.O,.H,.H,.I]
    ⟨2639,0⟩ ⟨6133,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00063 {P : Nat → Prop} (L : Laws P) : AtRow P 1009 1728 :=
  makeRow L 1009 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨3835,0⟩ ⟨10396,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00064 {P : Nat → Prop} (L : Laws P) : AtRow P 433 1728 :=
  makeRow L 433 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨1648,0⟩ ⟨8209,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00065 {P : Nat → Prop} (L : Laws P) : AtRow P 1585 1728 :=
  makeRow L 1585 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨6022,0⟩ ⟨12583,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00066 {P : Nat → Prop} (L : Laws P) : AtRow P 73 1728 :=
  makeRow L 73 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨281,0⟩ ⟨4561,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00067 {P : Nat → Prop} (L : Laws P) : AtRow P 1225 1728 :=
  makeRow L 1225 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨4655,0⟩ ⟨7477,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00068 {P : Nat → Prop} (L : Laws P) : AtRow P 649 1728 :=
  makeRow L 649 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨2468,0⟩ ⟨6019,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00069 {P : Nat → Prop} (L : Laws P) : AtRow P 49 1728 :=
  makeRow L 49 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨190,0⟩ ⟨6751,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00070 {P : Nat → Prop} (L : Laws P) : AtRow P 1201 1728 :=
  makeRow L 1201 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨4564,0⟩ ⟨11125,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00071 {P : Nat → Prop} (L : Laws P) : AtRow P 625 1728 :=
  makeRow L 625 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨2377,0⟩ ⟨8938,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00072 {P : Nat → Prop} (L : Laws P) : AtRow P 265 1728 :=
  makeRow L 265 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨1010,0⟩ ⟨5047,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00073 {P : Nat → Prop} (L : Laws P) : AtRow P 1417 1728 :=
  makeRow L 1417 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨5384,0⟩ ⟨7963,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00074 {P : Nat → Prop} (L : Laws P) : AtRow P 841 1728 :=
  makeRow L 841 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨3197,0⟩ ⟨6505,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00075 {P : Nat → Prop} (L : Laws P) : AtRow P 945 1728 :=
  makeRow L 945 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨3592,0⟩ ⟨10153,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00076 {P : Nat → Prop} (L : Laws P) : AtRow P 369 1728 :=
  makeRow L 369 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨1405,0⟩ ⟨7966,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00077 {P : Nat → Prop} (L : Laws P) : AtRow P 1521 1728 :=
  makeRow L 1521 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨5779,0⟩ ⟨12340,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00078 {P : Nat → Prop} (L : Laws P) : AtRow P 177 1728 :=
  makeRow L 177 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨676,0⟩ ⟨7237,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00079 {P : Nat → Prop} (L : Laws P) : AtRow P 1329 1728 :=
  makeRow L 1329 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨5050,0⟩ ⟨11611,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00080 {P : Nat → Prop} (L : Laws P) : AtRow P 753 1728 :=
  makeRow L 753 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨2863,0⟩ ⟨9424,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00081 {P : Nat → Prop} (L : Laws P) : AtRow P 969 1728 :=
  makeRow L 969 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨3683,0⟩ ⟨6829,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00082 {P : Nat → Prop} (L : Laws P) : AtRow P 393 1728 :=
  makeRow L 393 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨1496,0⟩ ⟨5371,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00083 {P : Nat → Prop} (L : Laws P) : AtRow P 1545 1728 :=
  makeRow L 1545 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨5870,0⟩ ⟨8287,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00084 {P : Nat → Prop} (L : Laws P) : AtRow P 201 1728 :=
  makeRow L 201 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨767,0⟩ ⟨4885,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00085 {P : Nat → Prop} (L : Laws P) : AtRow P 1353 1728 :=
  makeRow L 1353 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨5141,0⟩ ⟨7801,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00086 {P : Nat → Prop} (L : Laws P) : AtRow P 777 1728 :=
  makeRow L 777 1728
    [.O,.O,.O,.H,.O,.O,.H,.H]
    [.O,.O,.O,.H,.O,.O,.H,.H,.I]
    ⟨2954,0⟩ ⟨6343,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00087 {P : Nat → Prop} (L : Laws P) : AtRow P 1137 1728 :=
  makeRow L 1137 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨4321,0⟩ ⟨10882,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00088 {P : Nat → Prop} (L : Laws P) : AtRow P 561 1728 :=
  makeRow L 561 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨2134,0⟩ ⟨8695,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00089 {P : Nat → Prop} (L : Laws P) : AtRow P 1713 1728 :=
  makeRow L 1713 1728
    [.O,.O,.O,.H,.O,.H,.O,.H]
    [.O,.O,.O,.H,.O,.H,.O,.H]
    ⟨6508,0⟩ ⟨13069,6561⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00090 {P : Nat → Prop} (L : Laws P) : AtRow P 939 1728 :=
  makeRow L 939 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨3569,0⟩ ⟨6753,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00091 {P : Nat → Prop} (L : Laws P) : AtRow P 363 1728 :=
  makeRow L 363 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨1382,0⟩ ⟨5295,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00092 {P : Nat → Prop} (L : Laws P) : AtRow P 1515 1728 :=
  makeRow L 1515 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨5756,0⟩ ⟨8211,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00093 {P : Nat → Prop} (L : Laws P) : AtRow P 171 1728 :=
  makeRow L 171 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨653,0⟩ ⟨4809,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00094 {P : Nat → Prop} (L : Laws P) : AtRow P 1323 1728 :=
  makeRow L 1323 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨5027,0⟩ ⟨7725,4374⟩ (by decide) (by decide) (by decide) (by decide)

theorem l00095 {P : Nat → Prop} (L : Laws P) : AtRow P 747 1728 :=
  makeRow L 747 1728
    [.O,.O,.O,.O,.H,.O,.H,.H]
    [.O,.O,.O,.O,.H,.O,.H,.H,.I]
    ⟨2840,0⟩ ⟨6267,4374⟩ (by decide) (by decide) (by decide) (by decide)

end PrincipiaOneFamily
