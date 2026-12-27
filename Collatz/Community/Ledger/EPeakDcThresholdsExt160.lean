import Collatz.Community.Ledger.EPeakDcThresholdsExt152

/- [lean-e] dc sign thresholds m=1280..1287 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt152; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt160

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1280 : epeakE 3475 1280 < (1 + (8 / 3) * (2 / 3) ^ 1280) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3475) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3475) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3475 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1279) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1280) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1281) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1280) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1280 {s : ℕ} (hs : 3475 ≤ s) :
    epeakE s 1280 < (1 + (8 / 3) * (2 / 3) ^ 1280) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1280

theorem dc_neg_of_ge_m1280 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1280)) / 16 + G / (64 * 3 ^ 1280))
        + epeakE s 1280)
    (hs : 3475 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1280

theorem threshold_m1281 : epeakE 3478 1281 < (1 + (8 / 3) * (2 / 3) ^ 1281) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3478) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3478) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3478 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1280) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1281) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1282) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1281) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1281 {s : ℕ} (hs : 3478 ≤ s) :
    epeakE s 1281 < (1 + (8 / 3) * (2 / 3) ^ 1281) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1281

theorem dc_neg_of_ge_m1281 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1281)) / 16 + G / (64 * 3 ^ 1281))
        + epeakE s 1281)
    (hs : 3478 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1281

theorem threshold_m1282 : epeakE 3480 1282 < (1 + (8 / 3) * (2 / 3) ^ 1282) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3480) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3480) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3480 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1281) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1282) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1283) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1282) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1282 {s : ℕ} (hs : 3480 ≤ s) :
    epeakE s 1282 < (1 + (8 / 3) * (2 / 3) ^ 1282) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1282

theorem dc_neg_of_ge_m1282 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1282)) / 16 + G / (64 * 3 ^ 1282))
        + epeakE s 1282)
    (hs : 3480 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1282

theorem threshold_m1283 : epeakE 3483 1283 < (1 + (8 / 3) * (2 / 3) ^ 1283) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3483) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3483) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3483 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1282) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1283) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1284) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1283) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1283 {s : ℕ} (hs : 3483 ≤ s) :
    epeakE s 1283 < (1 + (8 / 3) * (2 / 3) ^ 1283) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1283

theorem dc_neg_of_ge_m1283 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1283)) / 16 + G / (64 * 3 ^ 1283))
        + epeakE s 1283)
    (hs : 3483 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1283

theorem threshold_m1284 : epeakE 3486 1284 < (1 + (8 / 3) * (2 / 3) ^ 1284) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3486) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3486) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3486 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1283) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1284) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1285) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1284) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1284 {s : ℕ} (hs : 3486 ≤ s) :
    epeakE s 1284 < (1 + (8 / 3) * (2 / 3) ^ 1284) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1284

theorem dc_neg_of_ge_m1284 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1284)) / 16 + G / (64 * 3 ^ 1284))
        + epeakE s 1284)
    (hs : 3486 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1284

theorem threshold_m1285 : epeakE 3489 1285 < (1 + (8 / 3) * (2 / 3) ^ 1285) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3489) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3489) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3489 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1284) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1285) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1286) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1285) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1285 {s : ℕ} (hs : 3489 ≤ s) :
    epeakE s 1285 < (1 + (8 / 3) * (2 / 3) ^ 1285) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1285

theorem dc_neg_of_ge_m1285 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1285)) / 16 + G / (64 * 3 ^ 1285))
        + epeakE s 1285)
    (hs : 3489 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1285

theorem threshold_m1286 : epeakE 3491 1286 < (1 + (8 / 3) * (2 / 3) ^ 1286) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3491) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3491) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3491 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1285) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1286) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1287) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1286) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1286 {s : ℕ} (hs : 3491 ≤ s) :
    epeakE s 1286 < (1 + (8 / 3) * (2 / 3) ^ 1286) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1286

theorem dc_neg_of_ge_m1286 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1286)) / 16 + G / (64 * 3 ^ 1286))
        + epeakE s 1286)
    (hs : 3491 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1286

theorem threshold_m1287 : epeakE 3494 1287 < (1 + (8 / 3) * (2 / 3) ^ 1287) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3494) = ((108 / 125 : ℝ) ^ 128) ^ 27 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3494) = ((2 / 3 : ℝ) ^ 128) ^ 27 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3494 + 2)) = ((2 : ℝ) ^ 128) ^ 27 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1286) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1287) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1288) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1287) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1287 {s : ℕ} (hs : 3494 ≤ s) :
    epeakE s 1287 < (1 + (8 / 3) * (2 / 3) ^ 1287) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1287

theorem dc_neg_of_ge_m1287 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1287)) / 16 + G / (64 * 3 ^ 1287))
        + epeakE s 1287)
    (hs : 3494 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1287

end CollatzConjecture.EPeakDcThresholdsExt160
