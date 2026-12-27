import Collatz.Community.Ledger.EPeakDcThresholdsExt278

-- [lean-e] dc sign thresholds m=2384..2391 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt278; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt298

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2384 : epeakE 6466 2384 < (1 + (8 / 3) * (2 / 3) ^ 2384) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6466) = (((108 / 125 : ℝ)) ^ 128) ^ 50 * ((108 / 125 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6466) = (((2 / 3 : ℝ)) ^ 128) ^ 50 * ((2 / 3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6466 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2383) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2384) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2385) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2384) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2384 {s : ℕ} (hs : 6466 ≤ s) :
    epeakE s 2384 < (1 + (8 / 3) * (2 / 3) ^ 2384) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2384

theorem dc_neg_of_ge_m2384 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2384)) / 16 + G / (64 * 3 ^ 2384))
        + epeakE s 2384)
    (hs : 6466 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2384


theorem threshold_m2385 : epeakE 6469 2385 < (1 + (8 / 3) * (2 / 3) ^ 2385) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6469) = (((108 / 125 : ℝ)) ^ 128) ^ 50 * ((108 / 125 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6469) = (((2 / 3 : ℝ)) ^ 128) ^ 50 * ((2 / 3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6469 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2384) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2385) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2386) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2385) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2385 {s : ℕ} (hs : 6469 ≤ s) :
    epeakE s 2385 < (1 + (8 / 3) * (2 / 3) ^ 2385) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2385

theorem dc_neg_of_ge_m2385 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2385)) / 16 + G / (64 * 3 ^ 2385))
        + epeakE s 2385)
    (hs : 6469 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2385


theorem threshold_m2386 : epeakE 6472 2386 < (1 + (8 / 3) * (2 / 3) ^ 2386) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6472) = (((108 / 125 : ℝ)) ^ 128) ^ 50 * ((108 / 125 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6472) = (((2 / 3 : ℝ)) ^ 128) ^ 50 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6472 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2385) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2386) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2387) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2386) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2386 {s : ℕ} (hs : 6472 ≤ s) :
    epeakE s 2386 < (1 + (8 / 3) * (2 / 3) ^ 2386) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2386

theorem dc_neg_of_ge_m2386 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2386)) / 16 + G / (64 * 3 ^ 2386))
        + epeakE s 2386)
    (hs : 6472 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2386


theorem threshold_m2387 : epeakE 6474 2387 < (1 + (8 / 3) * (2 / 3) ^ 2387) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6474) = (((108 / 125 : ℝ)) ^ 128) ^ 50 * ((108 / 125 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6474) = (((2 / 3 : ℝ)) ^ 128) ^ 50 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6474 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2386) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2387) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2388) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2387) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2387 {s : ℕ} (hs : 6474 ≤ s) :
    epeakE s 2387 < (1 + (8 / 3) * (2 / 3) ^ 2387) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2387

theorem dc_neg_of_ge_m2387 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2387)) / 16 + G / (64 * 3 ^ 2387))
        + epeakE s 2387)
    (hs : 6474 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2387


theorem threshold_m2388 : epeakE 6477 2388 < (1 + (8 / 3) * (2 / 3) ^ 2388) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6477) = (((108 / 125 : ℝ)) ^ 128) ^ 50 * ((108 / 125 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6477) = (((2 / 3 : ℝ)) ^ 128) ^ 50 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6477 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2387) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2388) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2389) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2388) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2388 {s : ℕ} (hs : 6477 ≤ s) :
    epeakE s 2388 < (1 + (8 / 3) * (2 / 3) ^ 2388) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2388

theorem dc_neg_of_ge_m2388 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2388)) / 16 + G / (64 * 3 ^ 2388))
        + epeakE s 2388)
    (hs : 6477 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2388


theorem threshold_m2389 : epeakE 6480 2389 < (1 + (8 / 3) * (2 / 3) ^ 2389) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6480) = (((108 / 125 : ℝ)) ^ 128) ^ 50 * ((108 / 125 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6480) = (((2 / 3 : ℝ)) ^ 128) ^ 50 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6480 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2388) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2389) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2390) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2389) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2389 {s : ℕ} (hs : 6480 ≤ s) :
    epeakE s 2389 < (1 + (8 / 3) * (2 / 3) ^ 2389) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2389

theorem dc_neg_of_ge_m2389 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2389)) / 16 + G / (64 * 3 ^ 2389))
        + epeakE s 2389)
    (hs : 6480 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2389


theorem threshold_m2390 : epeakE 6483 2390 < (1 + (8 / 3) * (2 / 3) ^ 2390) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6483) = (((108 / 125 : ℝ)) ^ 128) ^ 50 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6483) = (((2 / 3 : ℝ)) ^ 128) ^ 50 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6483 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2389) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2390) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2391) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2390) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2390 {s : ℕ} (hs : 6483 ≤ s) :
    epeakE s 2390 < (1 + (8 / 3) * (2 / 3) ^ 2390) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2390

theorem dc_neg_of_ge_m2390 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2390)) / 16 + G / (64 * 3 ^ 2390))
        + epeakE s 2390)
    (hs : 6483 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2390


theorem threshold_m2391 : epeakE 6485 2391 < (1 + (8 / 3) * (2 / 3) ^ 2391) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6485) = (((108 / 125 : ℝ)) ^ 128) ^ 50 * ((108 / 125 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6485) = (((2 / 3 : ℝ)) ^ 128) ^ 50 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6485 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2390) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2391) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2392) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2391) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2391 {s : ℕ} (hs : 6485 ≤ s) :
    epeakE s 2391 < (1 + (8 / 3) * (2 / 3) ^ 2391) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2391

theorem dc_neg_of_ge_m2391 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2391)) / 16 + G / (64 * 3 ^ 2391))
        + epeakE s 2391)
    (hs : 6485 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2391


end CollatzConjecture.EPeakDcThresholdsExt298
