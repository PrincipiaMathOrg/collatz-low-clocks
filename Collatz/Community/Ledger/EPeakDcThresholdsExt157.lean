import Collatz.Community.Ledger.EPeakDcThresholdsExt149

-- [lean-e] dc sign thresholds m=1256..1263 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt149; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt157

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1256 : epeakE 3410 1256 < (1 + (8 / 3) * (2 / 3) ^ 1256) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3410) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3410) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3410 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1255) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1256) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1257) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1256) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1256 {s : ℕ} (hs : 3410 ≤ s) :
    epeakE s 1256 < (1 + (8 / 3) * (2 / 3) ^ 1256) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1256

theorem dc_neg_of_ge_m1256 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1256)) / 16 + G / (64 * 3 ^ 1256))
        + epeakE s 1256)
    (hs : 3410 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1256


theorem threshold_m1257 : epeakE 3413 1257 < (1 + (8 / 3) * (2 / 3) ^ 1257) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3413) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3413) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3413 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1256) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1257) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1258) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1257) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1257 {s : ℕ} (hs : 3413 ≤ s) :
    epeakE s 1257 < (1 + (8 / 3) * (2 / 3) ^ 1257) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1257

theorem dc_neg_of_ge_m1257 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1257)) / 16 + G / (64 * 3 ^ 1257))
        + epeakE s 1257)
    (hs : 3413 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1257


theorem threshold_m1258 : epeakE 3415 1258 < (1 + (8 / 3) * (2 / 3) ^ 1258) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3415) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3415) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3415 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1257) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1258) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1259) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1258) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1258 {s : ℕ} (hs : 3415 ≤ s) :
    epeakE s 1258 < (1 + (8 / 3) * (2 / 3) ^ 1258) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1258

theorem dc_neg_of_ge_m1258 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1258)) / 16 + G / (64 * 3 ^ 1258))
        + epeakE s 1258)
    (hs : 3415 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1258


theorem threshold_m1259 : epeakE 3418 1259 < (1 + (8 / 3) * (2 / 3) ^ 1259) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3418) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3418) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3418 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1258) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1259) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1260) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1259) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1259 {s : ℕ} (hs : 3418 ≤ s) :
    epeakE s 1259 < (1 + (8 / 3) * (2 / 3) ^ 1259) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1259

theorem dc_neg_of_ge_m1259 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1259)) / 16 + G / (64 * 3 ^ 1259))
        + epeakE s 1259)
    (hs : 3418 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1259


theorem threshold_m1260 : epeakE 3421 1260 < (1 + (8 / 3) * (2 / 3) ^ 1260) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3421) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3421) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3421 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1259) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1260) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1261) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1260) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1260 {s : ℕ} (hs : 3421 ≤ s) :
    epeakE s 1260 < (1 + (8 / 3) * (2 / 3) ^ 1260) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1260

theorem dc_neg_of_ge_m1260 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1260)) / 16 + G / (64 * 3 ^ 1260))
        + epeakE s 1260)
    (hs : 3421 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1260


theorem threshold_m1261 : epeakE 3424 1261 < (1 + (8 / 3) * (2 / 3) ^ 1261) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3424) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3424) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3424 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1260) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1261) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1262) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1261) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1261 {s : ℕ} (hs : 3424 ≤ s) :
    epeakE s 1261 < (1 + (8 / 3) * (2 / 3) ^ 1261) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1261

theorem dc_neg_of_ge_m1261 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1261)) / 16 + G / (64 * 3 ^ 1261))
        + epeakE s 1261)
    (hs : 3424 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1261


theorem threshold_m1262 : epeakE 3426 1262 < (1 + (8 / 3) * (2 / 3) ^ 1262) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3426) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3426) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3426 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1261) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1262) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1263) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1262) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1262 {s : ℕ} (hs : 3426 ≤ s) :
    epeakE s 1262 < (1 + (8 / 3) * (2 / 3) ^ 1262) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1262

theorem dc_neg_of_ge_m1262 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1262)) / 16 + G / (64 * 3 ^ 1262))
        + epeakE s 1262)
    (hs : 3426 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1262


theorem threshold_m1263 : epeakE 3429 1263 < (1 + (8 / 3) * (2 / 3) ^ 1263) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3429) = (((108 / 125 : ℝ)) ^ 128) ^ 26 * ((108 / 125 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3429) = (((2 / 3 : ℝ)) ^ 128) ^ 26 * ((2 / 3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3429 + 2)) = ((2 : ℝ) ^ 128) ^ 26 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1262) = (((2 : ℝ)) ^ 128) ^ 9 * ((2 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1263) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1264) = (((3 : ℝ)) ^ 128) ^ 9 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1263) = (((2 / 3 : ℝ)) ^ 128) ^ 9 * ((2 / 3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1263 {s : ℕ} (hs : 3429 ≤ s) :
    epeakE s 1263 < (1 + (8 / 3) * (2 / 3) ^ 1263) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1263

theorem dc_neg_of_ge_m1263 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1263)) / 16 + G / (64 * 3 ^ 1263))
        + epeakE s 1263)
    (hs : 3429 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1263


end CollatzConjecture.EPeakDcThresholdsExt157
