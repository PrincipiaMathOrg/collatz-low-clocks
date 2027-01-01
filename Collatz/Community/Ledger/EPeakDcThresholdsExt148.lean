import Collatz.Community.Ledger.EPeakDcThresholdsExt141

/- [lean-e] dc sign thresholds m=1184..1191 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt148

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1184 : epeakE 3215 1184 < (1 + (8 / 3) * (2 / 3) ^ 1184) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3215) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3215) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3215 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1183) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1184) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1185) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1184) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1184 {s : ℕ} (hs : 3215 ≤ s) :
    epeakE s 1184 < (1 + (8 / 3) * (2 / 3) ^ 1184) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1184

theorem dc_neg_of_ge_m1184 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1184)) / 16 + G / (64 * 3 ^ 1184))
        + epeakE s 1184)
    (hs : 3215 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1184

theorem threshold_m1185 : epeakE 3218 1185 < (1 + (8 / 3) * (2 / 3) ^ 1185) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3218) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3218) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3218 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1184) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1185) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1186) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1185) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1185 {s : ℕ} (hs : 3218 ≤ s) :
    epeakE s 1185 < (1 + (8 / 3) * (2 / 3) ^ 1185) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1185

theorem dc_neg_of_ge_m1185 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1185)) / 16 + G / (64 * 3 ^ 1185))
        + epeakE s 1185)
    (hs : 3218 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1185

theorem threshold_m1186 : epeakE 3220 1186 < (1 + (8 / 3) * (2 / 3) ^ 1186) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3220) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3220) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3220 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1185) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1186) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1187) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1186) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1186 {s : ℕ} (hs : 3220 ≤ s) :
    epeakE s 1186 < (1 + (8 / 3) * (2 / 3) ^ 1186) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1186

theorem dc_neg_of_ge_m1186 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1186)) / 16 + G / (64 * 3 ^ 1186))
        + epeakE s 1186)
    (hs : 3220 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1186

theorem threshold_m1187 : epeakE 3223 1187 < (1 + (8 / 3) * (2 / 3) ^ 1187) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3223) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3223) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3223 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1186) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1187) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1188) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1187) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1187 {s : ℕ} (hs : 3223 ≤ s) :
    epeakE s 1187 < (1 + (8 / 3) * (2 / 3) ^ 1187) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1187

theorem dc_neg_of_ge_m1187 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1187)) / 16 + G / (64 * 3 ^ 1187))
        + epeakE s 1187)
    (hs : 3223 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1187

theorem threshold_m1188 : epeakE 3226 1188 < (1 + (8 / 3) * (2 / 3) ^ 1188) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3226) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3226) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3226 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1187) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1188) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1189) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1188) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1188 {s : ℕ} (hs : 3226 ≤ s) :
    epeakE s 1188 < (1 + (8 / 3) * (2 / 3) ^ 1188) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1188

theorem dc_neg_of_ge_m1188 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1188)) / 16 + G / (64 * 3 ^ 1188))
        + epeakE s 1188)
    (hs : 3226 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1188

theorem threshold_m1189 : epeakE 3228 1189 < (1 + (8 / 3) * (2 / 3) ^ 1189) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3228) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3228) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3228 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1188) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1189) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1190) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1189) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1189 {s : ℕ} (hs : 3228 ≤ s) :
    epeakE s 1189 < (1 + (8 / 3) * (2 / 3) ^ 1189) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1189

theorem dc_neg_of_ge_m1189 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1189)) / 16 + G / (64 * 3 ^ 1189))
        + epeakE s 1189)
    (hs : 3228 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1189

theorem threshold_m1190 : epeakE 3231 1190 < (1 + (8 / 3) * (2 / 3) ^ 1190) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3231) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3231) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3231 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1189) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1190) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1191) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1190) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1190 {s : ℕ} (hs : 3231 ≤ s) :
    epeakE s 1190 < (1 + (8 / 3) * (2 / 3) ^ 1190) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1190

theorem dc_neg_of_ge_m1190 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1190)) / 16 + G / (64 * 3 ^ 1190))
        + epeakE s 1190)
    (hs : 3231 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1190

theorem threshold_m1191 : epeakE 3234 1191 < (1 + (8 / 3) * (2 / 3) ^ 1191) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3234) = ((108 / 125 : ℝ) ^ 128) ^ 25 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3234) = ((2 / 3 : ℝ) ^ 128) ^ 25 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3234 + 2)) = ((2 : ℝ) ^ 128) ^ 25 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1190) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1191) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1192) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1191) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1191 {s : ℕ} (hs : 3234 ≤ s) :
    epeakE s 1191 < (1 + (8 / 3) * (2 / 3) ^ 1191) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1191

theorem dc_neg_of_ge_m1191 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1191)) / 16 + G / (64 * 3 ^ 1191))
        + epeakE s 1191)
    (hs : 3234 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1191

end CollatzConjecture.EPeakDcThresholdsExt148
