import Collatz.Community.Ledger.EPeakDcThresholdsExt126

-- [lean-e] dc sign thresholds m=1096..1103 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt126; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt137

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1096 : epeakE 2977 1096 < (1 + (8 / 3) * (2 / 3) ^ 1096) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2977) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2977) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2977 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1095) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1096) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1097) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1096) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1096 {s : ℕ} (hs : 2977 ≤ s) :
    epeakE s 1096 < (1 + (8 / 3) * (2 / 3) ^ 1096) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1096

theorem dc_neg_of_ge_m1096 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1096)) / 16 + G / (64 * 3 ^ 1096))
        + epeakE s 1096)
    (hs : 2977 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1096


theorem threshold_m1097 : epeakE 2979 1097 < (1 + (8 / 3) * (2 / 3) ^ 1097) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2979) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2979) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2979 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1096) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1097) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1098) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1097) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1097 {s : ℕ} (hs : 2979 ≤ s) :
    epeakE s 1097 < (1 + (8 / 3) * (2 / 3) ^ 1097) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1097

theorem dc_neg_of_ge_m1097 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1097)) / 16 + G / (64 * 3 ^ 1097))
        + epeakE s 1097)
    (hs : 2979 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1097


theorem threshold_m1098 : epeakE 2982 1098 < (1 + (8 / 3) * (2 / 3) ^ 1098) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2982) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2982) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2982 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1097) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1098) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1099) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1098) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1098 {s : ℕ} (hs : 2982 ≤ s) :
    epeakE s 1098 < (1 + (8 / 3) * (2 / 3) ^ 1098) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1098

theorem dc_neg_of_ge_m1098 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1098)) / 16 + G / (64 * 3 ^ 1098))
        + epeakE s 1098)
    (hs : 2982 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1098


theorem threshold_m1099 : epeakE 2985 1099 < (1 + (8 / 3) * (2 / 3) ^ 1099) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2985) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2985) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2985 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1098) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1099) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1100) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1099) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1099 {s : ℕ} (hs : 2985 ≤ s) :
    epeakE s 1099 < (1 + (8 / 3) * (2 / 3) ^ 1099) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1099

theorem dc_neg_of_ge_m1099 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1099)) / 16 + G / (64 * 3 ^ 1099))
        + epeakE s 1099)
    (hs : 2985 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1099


theorem threshold_m1100 : epeakE 2987 1100 < (1 + (8 / 3) * (2 / 3) ^ 1100) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2987) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2987) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2987 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1099) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1100) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1101) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1100) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1100 {s : ℕ} (hs : 2987 ≤ s) :
    epeakE s 1100 < (1 + (8 / 3) * (2 / 3) ^ 1100) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1100

theorem dc_neg_of_ge_m1100 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1100)) / 16 + G / (64 * 3 ^ 1100))
        + epeakE s 1100)
    (hs : 2987 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1100


theorem threshold_m1101 : epeakE 2990 1101 < (1 + (8 / 3) * (2 / 3) ^ 1101) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2990) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2990) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2990 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1100) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1101) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1102) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1101) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1101 {s : ℕ} (hs : 2990 ≤ s) :
    epeakE s 1101 < (1 + (8 / 3) * (2 / 3) ^ 1101) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1101

theorem dc_neg_of_ge_m1101 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1101)) / 16 + G / (64 * 3 ^ 1101))
        + epeakE s 1101)
    (hs : 2990 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1101


theorem threshold_m1102 : epeakE 2993 1102 < (1 + (8 / 3) * (2 / 3) ^ 1102) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2993) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2993) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2993 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1101) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1102) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1103) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1102) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1102 {s : ℕ} (hs : 2993 ≤ s) :
    epeakE s 1102 < (1 + (8 / 3) * (2 / 3) ^ 1102) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1102

theorem dc_neg_of_ge_m1102 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1102)) / 16 + G / (64 * 3 ^ 1102))
        + epeakE s 1102)
    (hs : 2993 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1102


theorem threshold_m1103 : epeakE 2995 1103 < (1 + (8 / 3) * (2 / 3) ^ 1103) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2995) = (((108 / 125 : ℝ)) ^ 128) ^ 23 * ((108 / 125 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2995) = (((2 / 3 : ℝ)) ^ 128) ^ 23 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2995 + 2)) = ((2 : ℝ) ^ 128) ^ 23 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1102) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1103) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1104) = (((3 : ℝ)) ^ 128) ^ 8 * ((3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1103) = (((2 / 3 : ℝ)) ^ 128) ^ 8 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1103 {s : ℕ} (hs : 2995 ≤ s) :
    epeakE s 1103 < (1 + (8 / 3) * (2 / 3) ^ 1103) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1103

theorem dc_neg_of_ge_m1103 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1103)) / 16 + G / (64 * 3 ^ 1103))
        + epeakE s 1103)
    (hs : 2995 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1103


end CollatzConjecture.EPeakDcThresholdsExt137
