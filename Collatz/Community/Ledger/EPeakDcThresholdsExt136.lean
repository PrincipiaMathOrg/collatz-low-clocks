import Collatz.Community.Ledger.EPeakDcThresholdsExt131

/- [lean-e] dc sign thresholds m=1088..1095 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt131; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt136

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1088 : epeakE 2955 1088 < (1 + (8 / 3) * (2 / 3) ^ 1088) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2955) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2955) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2955 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1087) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1088) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1089) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1088) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1088 {s : ℕ} (hs : 2955 ≤ s) :
    epeakE s 1088 < (1 + (8 / 3) * (2 / 3) ^ 1088) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1088

theorem dc_neg_of_ge_m1088 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1088)) / 16 + G / (64 * 3 ^ 1088))
        + epeakE s 1088)
    (hs : 2955 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1088

theorem threshold_m1089 : epeakE 2958 1089 < (1 + (8 / 3) * (2 / 3) ^ 1089) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2958) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2958) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2958 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1088) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1089) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1090) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1089) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1089 {s : ℕ} (hs : 2958 ≤ s) :
    epeakE s 1089 < (1 + (8 / 3) * (2 / 3) ^ 1089) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1089

theorem dc_neg_of_ge_m1089 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1089)) / 16 + G / (64 * 3 ^ 1089))
        + epeakE s 1089)
    (hs : 2958 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1089

theorem threshold_m1090 : epeakE 2960 1090 < (1 + (8 / 3) * (2 / 3) ^ 1090) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2960) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2960) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2960 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1089) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1090) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1091) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1090) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1090 {s : ℕ} (hs : 2960 ≤ s) :
    epeakE s 1090 < (1 + (8 / 3) * (2 / 3) ^ 1090) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1090

theorem dc_neg_of_ge_m1090 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1090)) / 16 + G / (64 * 3 ^ 1090))
        + epeakE s 1090)
    (hs : 2960 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1090

theorem threshold_m1091 : epeakE 2963 1091 < (1 + (8 / 3) * (2 / 3) ^ 1091) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2963) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2963) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2963 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1090) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1091) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1092) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1091) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1091 {s : ℕ} (hs : 2963 ≤ s) :
    epeakE s 1091 < (1 + (8 / 3) * (2 / 3) ^ 1091) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1091

theorem dc_neg_of_ge_m1091 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1091)) / 16 + G / (64 * 3 ^ 1091))
        + epeakE s 1091)
    (hs : 2963 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1091

theorem threshold_m1092 : epeakE 2966 1092 < (1 + (8 / 3) * (2 / 3) ^ 1092) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2966) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2966) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2966 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1091) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1092) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1093) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1092) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1092 {s : ℕ} (hs : 2966 ≤ s) :
    epeakE s 1092 < (1 + (8 / 3) * (2 / 3) ^ 1092) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1092

theorem dc_neg_of_ge_m1092 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1092)) / 16 + G / (64 * 3 ^ 1092))
        + epeakE s 1092)
    (hs : 2966 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1092

theorem threshold_m1093 : epeakE 2968 1093 < (1 + (8 / 3) * (2 / 3) ^ 1093) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2968) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2968) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2968 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1092) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1093) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1094) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1093) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1093 {s : ℕ} (hs : 2968 ≤ s) :
    epeakE s 1093 < (1 + (8 / 3) * (2 / 3) ^ 1093) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1093

theorem dc_neg_of_ge_m1093 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1093)) / 16 + G / (64 * 3 ^ 1093))
        + epeakE s 1093)
    (hs : 2968 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1093

theorem threshold_m1094 : epeakE 2971 1094 < (1 + (8 / 3) * (2 / 3) ^ 1094) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2971) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2971) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2971 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1093) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1094) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1095) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1094) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1094 {s : ℕ} (hs : 2971 ≤ s) :
    epeakE s 1094 < (1 + (8 / 3) * (2 / 3) ^ 1094) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1094

theorem dc_neg_of_ge_m1094 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1094)) / 16 + G / (64 * 3 ^ 1094))
        + epeakE s 1094)
    (hs : 2971 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1094

theorem threshold_m1095 : epeakE 2974 1095 < (1 + (8 / 3) * (2 / 3) ^ 1095) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2974) = ((108 / 125 : ℝ) ^ 128) ^ 23 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2974) = ((2 / 3 : ℝ) ^ 128) ^ 23 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2974 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1094) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1095) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1096) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1095) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1095 {s : ℕ} (hs : 2974 ≤ s) :
    epeakE s 1095 < (1 + (8 / 3) * (2 / 3) ^ 1095) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1095

theorem dc_neg_of_ge_m1095 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1095)) / 16 + G / (64 * 3 ^ 1095))
        + epeakE s 1095)
    (hs : 2974 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1095

end CollatzConjecture.EPeakDcThresholdsExt136
