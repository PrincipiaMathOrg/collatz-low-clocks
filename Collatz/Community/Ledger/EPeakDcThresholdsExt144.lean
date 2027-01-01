import Collatz.Community.Ledger.EPeakDcThresholdsExt137

-- [lean-e] dc sign thresholds m=1152..1159 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt137; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt144

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1152 : epeakE 3128 1152 < (1 + (8 / 3) * (2 / 3) ^ 1152) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3128) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3128) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3128 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1151) = (((2 : ℝ)) ^ 128) ^ 8 * ((2 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1152) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1153) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1152) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1152 {s : ℕ} (hs : 3128 ≤ s) :
    epeakE s 1152 < (1 + (8 / 3) * (2 / 3) ^ 1152) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1152

theorem dc_neg_of_ge_m1152 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1152)) / 16 + G / (64 * 3 ^ 1152))
        + epeakE s 1152)
    (hs : 3128 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1152


theorem threshold_m1153 : epeakE 3131 1153 < (1 + (8 / 3) * (2 / 3) ^ 1153) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3131) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3131) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3131 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1152) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1153) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1154) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1153) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1153 {s : ℕ} (hs : 3131 ≤ s) :
    epeakE s 1153 < (1 + (8 / 3) * (2 / 3) ^ 1153) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1153

theorem dc_neg_of_ge_m1153 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1153)) / 16 + G / (64 * 3 ^ 1153))
        + epeakE s 1153)
    (hs : 3131 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1153


theorem threshold_m1154 : epeakE 3134 1154 < (1 + (8 / 3) * (2 / 3) ^ 1154) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3134) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3134) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3134 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1153) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1154) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1155) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1154) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1154 {s : ℕ} (hs : 3134 ≤ s) :
    epeakE s 1154 < (1 + (8 / 3) * (2 / 3) ^ 1154) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1154

theorem dc_neg_of_ge_m1154 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1154)) / 16 + G / (64 * 3 ^ 1154))
        + epeakE s 1154)
    (hs : 3134 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1154


theorem threshold_m1155 : epeakE 3136 1155 < (1 + (8 / 3) * (2 / 3) ^ 1155) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3136) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3136) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3136 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1154) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1155) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1156) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1155) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1155 {s : ℕ} (hs : 3136 ≤ s) :
    epeakE s 1155 < (1 + (8 / 3) * (2 / 3) ^ 1155) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1155

theorem dc_neg_of_ge_m1155 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1155)) / 16 + G / (64 * 3 ^ 1155))
        + epeakE s 1155)
    (hs : 3136 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1155


theorem threshold_m1156 : epeakE 3139 1156 < (1 + (8 / 3) * (2 / 3) ^ 1156) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3139) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3139) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3139 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1155) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1156) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1157) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1156) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1156 {s : ℕ} (hs : 3139 ≤ s) :
    epeakE s 1156 < (1 + (8 / 3) * (2 / 3) ^ 1156) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1156

theorem dc_neg_of_ge_m1156 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1156)) / 16 + G / (64 * 3 ^ 1156))
        + epeakE s 1156)
    (hs : 3139 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1156


theorem threshold_m1157 : epeakE 3142 1157 < (1 + (8 / 3) * (2 / 3) ^ 1157) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3142) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3142) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3142 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1156) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1157) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1158) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1157) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1157 {s : ℕ} (hs : 3142 ≤ s) :
    epeakE s 1157 < (1 + (8 / 3) * (2 / 3) ^ 1157) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1157

theorem dc_neg_of_ge_m1157 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1157)) / 16 + G / (64 * 3 ^ 1157))
        + epeakE s 1157)
    (hs : 3142 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1157


theorem threshold_m1158 : epeakE 3145 1158 < (1 + (8 / 3) * (2 / 3) ^ 1158) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3145) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3145) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3145 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1157) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1158) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1159) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1158) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1158 {s : ℕ} (hs : 3145 ≤ s) :
    epeakE s 1158 < (1 + (8 / 3) * (2 / 3) ^ 1158) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1158

theorem dc_neg_of_ge_m1158 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1158)) / 16 + G / (64 * 3 ^ 1158))
        + epeakE s 1158)
    (hs : 3145 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1158


theorem threshold_m1159 : epeakE 3147 1159 < (1 + (8 / 3) * (2 / 3) ^ 1159) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3147) = (((108 / 125 : ℝ)) ^ 128) ^ 24 * ((108 / 125 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3147) = (((2 / 3 : ℝ)) ^ 128) ^ 24 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3147 + 2)) = ((2 : ℝ) ^ 128) ^ 24 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1158) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1159) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1160) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1159) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1159 {s : ℕ} (hs : 3147 ≤ s) :
    epeakE s 1159 < (1 + (8 / 3) * (2 / 3) ^ 1159) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1159

theorem dc_neg_of_ge_m1159 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1159)) / 16 + G / (64 * 3 ^ 1159))
        + epeakE s 1159)
    (hs : 3147 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1159


end CollatzConjecture.EPeakDcThresholdsExt144
