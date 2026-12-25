import Collatz.Community.Ledger.EPeakDcThresholdsExt145

-- [lean-e] dc sign thresholds m=1232..1239 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt145; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt154

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1232 : epeakE 3345 1232 < (1 + (8 / 3) * (2 / 3) ^ 1232) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3345) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3345) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3345 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1231) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1232) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1233) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1232) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1232 {s : ℕ} (hs : 3345 ≤ s) :
    epeakE s 1232 < (1 + (8 / 3) * (2 / 3) ^ 1232) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1232

theorem dc_neg_of_ge_m1232 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1232)) / 16 + G / (64 * 3 ^ 1232))
        + epeakE s 1232)
    (hs : 3345 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1232


theorem threshold_m1233 : epeakE 3348 1233 < (1 + (8 / 3) * (2 / 3) ^ 1233) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3348) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3348) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3348 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1232) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1233) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1234) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1233) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1233 {s : ℕ} (hs : 3348 ≤ s) :
    epeakE s 1233 < (1 + (8 / 3) * (2 / 3) ^ 1233) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1233

theorem dc_neg_of_ge_m1233 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1233)) / 16 + G / (64 * 3 ^ 1233))
        + epeakE s 1233)
    (hs : 3348 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1233


theorem threshold_m1234 : epeakE 3350 1234 < (1 + (8 / 3) * (2 / 3) ^ 1234) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3350) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3350) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3350 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1233) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1234) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1235) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1234) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1234 {s : ℕ} (hs : 3350 ≤ s) :
    epeakE s 1234 < (1 + (8 / 3) * (2 / 3) ^ 1234) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1234

theorem dc_neg_of_ge_m1234 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1234)) / 16 + G / (64 * 3 ^ 1234))
        + epeakE s 1234)
    (hs : 3350 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1234


theorem threshold_m1235 : epeakE 3353 1235 < (1 + (8 / 3) * (2 / 3) ^ 1235) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3353) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3353) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3353 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1234) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1235) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1236) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1235) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1235 {s : ℕ} (hs : 3353 ≤ s) :
    epeakE s 1235 < (1 + (8 / 3) * (2 / 3) ^ 1235) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1235

theorem dc_neg_of_ge_m1235 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1235)) / 16 + G / (64 * 3 ^ 1235))
        + epeakE s 1235)
    (hs : 3353 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1235


theorem threshold_m1236 : epeakE 3356 1236 < (1 + (8 / 3) * (2 / 3) ^ 1236) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3356) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3356) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3356 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1235) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1236) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1237) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1236) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1236 {s : ℕ} (hs : 3356 ≤ s) :
    epeakE s 1236 < (1 + (8 / 3) * (2 / 3) ^ 1236) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1236

theorem dc_neg_of_ge_m1236 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1236)) / 16 + G / (64 * 3 ^ 1236))
        + epeakE s 1236)
    (hs : 3356 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1236


theorem threshold_m1237 : epeakE 3359 1237 < (1 + (8 / 3) * (2 / 3) ^ 1237) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3359) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3359) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3359 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1236) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1237) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1238) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1237) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1237 {s : ℕ} (hs : 3359 ≤ s) :
    epeakE s 1237 < (1 + (8 / 3) * (2 / 3) ^ 1237) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1237

theorem dc_neg_of_ge_m1237 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1237)) / 16 + G / (64 * 3 ^ 1237))
        + epeakE s 1237)
    (hs : 3359 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1237


theorem threshold_m1238 : epeakE 3361 1238 < (1 + (8 / 3) * (2 / 3) ^ 1238) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3361) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3361) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3361 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1237) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1238) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1239) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1238) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1238 {s : ℕ} (hs : 3361 ≤ s) :
    epeakE s 1238 < (1 + (8 / 3) * (2 / 3) ^ 1238) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1238

theorem dc_neg_of_ge_m1238 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1238)) / 16 + G / (64 * 3 ^ 1238))
        + epeakE s 1238)
    (hs : 3361 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1238


theorem threshold_m1239 : epeakE 3364 1239 < (1 + (8 / 3) * (2 / 3) ^ 1239) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3364) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3364) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3364 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1238) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1239) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1240) = ((3 : ℝ) ^ 128) ^ 9 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1239) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1239 {s : ℕ} (hs : 3364 ≤ s) :
    epeakE s 1239 < (1 + (8 / 3) * (2 / 3) ^ 1239) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1239

theorem dc_neg_of_ge_m1239 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1239)) / 16 + G / (64 * 3 ^ 1239))
        + epeakE s 1239)
    (hs : 3364 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1239


end CollatzConjecture.EPeakDcThresholdsExt154
