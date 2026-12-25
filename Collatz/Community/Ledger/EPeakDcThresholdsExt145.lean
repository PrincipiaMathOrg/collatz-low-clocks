import Collatz.Community.Ledger.EPeakDcThresholdsExt127

-- [lean-e] dc sign thresholds m=1160..1167 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt127; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt145

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1160 : epeakE 3150 1160 < (1 + (8 / 3) * (2 / 3) ^ 1160) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3150) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3150) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3150 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1159) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1160) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1161) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1160) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1160 {s : ℕ} (hs : 3150 ≤ s) :
    epeakE s 1160 < (1 + (8 / 3) * (2 / 3) ^ 1160) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1160

theorem dc_neg_of_ge_m1160 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1160)) / 16 + G / (64 * 3 ^ 1160))
        + epeakE s 1160)
    (hs : 3150 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1160


theorem threshold_m1161 : epeakE 3153 1161 < (1 + (8 / 3) * (2 / 3) ^ 1161) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3153) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3153) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3153 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1160) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1161) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1162) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1161) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1161 {s : ℕ} (hs : 3153 ≤ s) :
    epeakE s 1161 < (1 + (8 / 3) * (2 / 3) ^ 1161) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1161

theorem dc_neg_of_ge_m1161 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1161)) / 16 + G / (64 * 3 ^ 1161))
        + epeakE s 1161)
    (hs : 3153 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1161


theorem threshold_m1162 : epeakE 3155 1162 < (1 + (8 / 3) * (2 / 3) ^ 1162) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3155) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3155) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3155 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1161) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1162) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1163) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1162) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1162 {s : ℕ} (hs : 3155 ≤ s) :
    epeakE s 1162 < (1 + (8 / 3) * (2 / 3) ^ 1162) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1162

theorem dc_neg_of_ge_m1162 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1162)) / 16 + G / (64 * 3 ^ 1162))
        + epeakE s 1162)
    (hs : 3155 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1162


theorem threshold_m1163 : epeakE 3158 1163 < (1 + (8 / 3) * (2 / 3) ^ 1163) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3158) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3158) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3158 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1162) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1163) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1164) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1163) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1163 {s : ℕ} (hs : 3158 ≤ s) :
    epeakE s 1163 < (1 + (8 / 3) * (2 / 3) ^ 1163) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1163

theorem dc_neg_of_ge_m1163 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1163)) / 16 + G / (64 * 3 ^ 1163))
        + epeakE s 1163)
    (hs : 3158 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1163


theorem threshold_m1164 : epeakE 3161 1164 < (1 + (8 / 3) * (2 / 3) ^ 1164) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3161) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3161) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3161 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1163) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1164) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1165) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1164) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1164 {s : ℕ} (hs : 3161 ≤ s) :
    epeakE s 1164 < (1 + (8 / 3) * (2 / 3) ^ 1164) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1164

theorem dc_neg_of_ge_m1164 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1164)) / 16 + G / (64 * 3 ^ 1164))
        + epeakE s 1164)
    (hs : 3161 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1164


theorem threshold_m1165 : epeakE 3163 1165 < (1 + (8 / 3) * (2 / 3) ^ 1165) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3163) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3163) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3163 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1164) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1165) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1166) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1165) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1165 {s : ℕ} (hs : 3163 ≤ s) :
    epeakE s 1165 < (1 + (8 / 3) * (2 / 3) ^ 1165) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1165

theorem dc_neg_of_ge_m1165 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1165)) / 16 + G / (64 * 3 ^ 1165))
        + epeakE s 1165)
    (hs : 3163 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1165


theorem threshold_m1166 : epeakE 3166 1166 < (1 + (8 / 3) * (2 / 3) ^ 1166) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3166) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3166) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3166 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1165) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1166) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1167) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1166) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1166 {s : ℕ} (hs : 3166 ≤ s) :
    epeakE s 1166 < (1 + (8 / 3) * (2 / 3) ^ 1166) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1166

theorem dc_neg_of_ge_m1166 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1166)) / 16 + G / (64 * 3 ^ 1166))
        + epeakE s 1166)
    (hs : 3166 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1166


theorem threshold_m1167 : epeakE 3169 1167 < (1 + (8 / 3) * (2 / 3) ^ 1167) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3169) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3169) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3169 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1166) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1167) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1168) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1167) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1167 {s : ℕ} (hs : 3169 ≤ s) :
    epeakE s 1167 < (1 + (8 / 3) * (2 / 3) ^ 1167) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1167

theorem dc_neg_of_ge_m1167 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1167)) / 16 + G / (64 * 3 ^ 1167))
        + epeakE s 1167)
    (hs : 3169 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1167


end CollatzConjecture.EPeakDcThresholdsExt145
