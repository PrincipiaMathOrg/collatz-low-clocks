import Collatz.Community.Ledger.EPeakDcThresholdsExt128

-- [lean-e] dc sign thresholds m=1112..1119 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt128; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt139

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1112 : epeakE 3020 1112 < (1 + (8 / 3) * (2 / 3) ^ 1112) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3020) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3020) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3022) = (((2 : ℝ)) ^ 128) ^ 23 * ((2 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1111) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1112) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1113) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1112) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1112 {s : ℕ} (hs : 3020 ≤ s) :
    epeakE s 1112 < (1 + (8 / 3) * (2 / 3) ^ 1112) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1112

theorem dc_neg_of_ge_m1112 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1112)) / 16 + G / (64 * 3 ^ 1112))
        + epeakE s 1112)
    (hs : 3020 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1112

theorem threshold_m1113 : epeakE 3023 1113 < (1 + (8 / 3) * (2 / 3) ^ 1113) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3023) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3023) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3025) = (((2 : ℝ)) ^ 128) ^ 23 * ((2 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1112) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1113) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1114) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1113) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1113 {s : ℕ} (hs : 3023 ≤ s) :
    epeakE s 1113 < (1 + (8 / 3) * (2 / 3) ^ 1113) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1113

theorem dc_neg_of_ge_m1113 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1113)) / 16 + G / (64 * 3 ^ 1113))
        + epeakE s 1113)
    (hs : 3023 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1113

theorem threshold_m1114 : epeakE 3025 1114 < (1 + (8 / 3) * (2 / 3) ^ 1114) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3025) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3025) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3027) = (((2 : ℝ)) ^ 128) ^ 23 * ((2 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1113) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1114) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1115) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1114) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1114 {s : ℕ} (hs : 3025 ≤ s) :
    epeakE s 1114 < (1 + (8 / 3) * (2 / 3) ^ 1114) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1114

theorem dc_neg_of_ge_m1114 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1114)) / 16 + G / (64 * 3 ^ 1114))
        + epeakE s 1114)
    (hs : 3025 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1114

theorem threshold_m1115 : epeakE 3028 1115 < (1 + (8 / 3) * (2 / 3) ^ 1115) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3028) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3028) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3030) = (((2 : ℝ)) ^ 128) ^ 23 * ((2 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1114) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1115) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1116) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1115) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1115 {s : ℕ} (hs : 3028 ≤ s) :
    epeakE s 1115 < (1 + (8 / 3) * (2 / 3) ^ 1115) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1115

theorem dc_neg_of_ge_m1115 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1115)) / 16 + G / (64 * 3 ^ 1115))
        + epeakE s 1115)
    (hs : 3028 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1115

theorem threshold_m1116 : epeakE 3031 1116 < (1 + (8 / 3) * (2 / 3) ^ 1116) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3031) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3031) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3033) = (((2 : ℝ)) ^ 128) ^ 23 * ((2 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1115) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1116) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1117) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1116) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1116 {s : ℕ} (hs : 3031 ≤ s) :
    epeakE s 1116 < (1 + (8 / 3) * (2 / 3) ^ 1116) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1116

theorem dc_neg_of_ge_m1116 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1116)) / 16 + G / (64 * 3 ^ 1116))
        + epeakE s 1116)
    (hs : 3031 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1116

theorem threshold_m1117 : epeakE 3033 1117 < (1 + (8 / 3) * (2 / 3) ^ 1117) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3033) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3033) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3035) = (((2 : ℝ)) ^ 128) ^ 23 * ((2 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1116) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1117) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1118) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1117) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1117 {s : ℕ} (hs : 3033 ≤ s) :
    epeakE s 1117 < (1 + (8 / 3) * (2 / 3) ^ 1117) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1117

theorem dc_neg_of_ge_m1117 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1117)) / 16 + G / (64 * 3 ^ 1117))
        + epeakE s 1117)
    (hs : 3033 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1117

theorem threshold_m1118 : epeakE 3036 1118 < (1 + (8 / 3) * (2 / 3) ^ 1118) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3036) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3036) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3038) = (((2 : ℝ)) ^ 128) ^ 23 * ((2 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1117) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1118) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1119) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1118) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1118 {s : ℕ} (hs : 3036 ≤ s) :
    epeakE s 1118 < (1 + (8 / 3) * (2 / 3) ^ 1118) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1118

theorem dc_neg_of_ge_m1118 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1118)) / 16 + G / (64 * 3 ^ 1118))
        + epeakE s 1118)
    (hs : 3036 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1118

theorem threshold_m1119 : epeakE 3039 1119 < (1 + (8 / 3) * (2 / 3) ^ 1119) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3039) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3039) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 3041) = (((2 : ℝ)) ^ 128) ^ 23 * ((2 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1118) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1119) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1120) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1119) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1119 {s : ℕ} (hs : 3039 ≤ s) :
    epeakE s 1119 < (1 + (8 / 3) * (2 / 3) ^ 1119) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1119

theorem dc_neg_of_ge_m1119 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1119)) / 16 + G / (64 * 3 ^ 1119))
        + epeakE s 1119)
    (hs : 3039 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1119

end CollatzConjecture.EPeakDcThresholdsExt139
