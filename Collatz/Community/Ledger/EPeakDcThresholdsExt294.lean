import Collatz.Community.Ledger.EPeakDcThresholdsExt286

-- [lean-e] dc sign thresholds m=2352..2359 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt286; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt294

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2352 : epeakE 6380 2352 < (1 + (8 / 3) * (2 / 3) ^ 2352) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6380) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6380) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6380 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2351) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2352) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2353) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2352) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2352 {s : ℕ} (hs : 6380 ≤ s) :
    epeakE s 2352 < (1 + (8 / 3) * (2 / 3) ^ 2352) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2352

theorem dc_neg_of_ge_m2352 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2352)) / 16 + G / (64 * 3 ^ 2352))
        + epeakE s 2352)
    (hs : 6380 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2352


theorem threshold_m2353 : epeakE 6382 2353 < (1 + (8 / 3) * (2 / 3) ^ 2353) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6382) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6382) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6382 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2352) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2353) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2354) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2353) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2353 {s : ℕ} (hs : 6382 ≤ s) :
    epeakE s 2353 < (1 + (8 / 3) * (2 / 3) ^ 2353) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2353

theorem dc_neg_of_ge_m2353 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2353)) / 16 + G / (64 * 3 ^ 2353))
        + epeakE s 2353)
    (hs : 6382 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2353


theorem threshold_m2354 : epeakE 6385 2354 < (1 + (8 / 3) * (2 / 3) ^ 2354) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6385) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6385) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6385 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2353) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2354) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2355) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2354) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2354 {s : ℕ} (hs : 6385 ≤ s) :
    epeakE s 2354 < (1 + (8 / 3) * (2 / 3) ^ 2354) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2354

theorem dc_neg_of_ge_m2354 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2354)) / 16 + G / (64 * 3 ^ 2354))
        + epeakE s 2354)
    (hs : 6385 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2354


theorem threshold_m2355 : epeakE 6388 2355 < (1 + (8 / 3) * (2 / 3) ^ 2355) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6388) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6388) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6388 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2354) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2355) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2356) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2355) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2355 {s : ℕ} (hs : 6388 ≤ s) :
    epeakE s 2355 < (1 + (8 / 3) * (2 / 3) ^ 2355) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2355

theorem dc_neg_of_ge_m2355 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2355)) / 16 + G / (64 * 3 ^ 2355))
        + epeakE s 2355)
    (hs : 6388 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2355


theorem threshold_m2356 : epeakE 6390 2356 < (1 + (8 / 3) * (2 / 3) ^ 2356) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6390) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6390) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6390 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2355) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2356) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2357) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2356) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2356 {s : ℕ} (hs : 6390 ≤ s) :
    epeakE s 2356 < (1 + (8 / 3) * (2 / 3) ^ 2356) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2356

theorem dc_neg_of_ge_m2356 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2356)) / 16 + G / (64 * 3 ^ 2356))
        + epeakE s 2356)
    (hs : 6390 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2356


theorem threshold_m2357 : epeakE 6393 2357 < (1 + (8 / 3) * (2 / 3) ^ 2357) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6393) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6393) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6393 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2356) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2357) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2358) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2357) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2357 {s : ℕ} (hs : 6393 ≤ s) :
    epeakE s 2357 < (1 + (8 / 3) * (2 / 3) ^ 2357) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2357

theorem dc_neg_of_ge_m2357 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2357)) / 16 + G / (64 * 3 ^ 2357))
        + epeakE s 2357)
    (hs : 6393 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2357


theorem threshold_m2358 : epeakE 6396 2358 < (1 + (8 / 3) * (2 / 3) ^ 2358) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6396) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6396) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6396 + 2)) = ((2 : ℝ) ^ 128) ^ 49 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2357) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2358) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2359) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2358) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2358 {s : ℕ} (hs : 6396 ≤ s) :
    epeakE s 2358 < (1 + (8 / 3) * (2 / 3) ^ 2358) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2358

theorem dc_neg_of_ge_m2358 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2358)) / 16 + G / (64 * 3 ^ 2358))
        + epeakE s 2358)
    (hs : 6396 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2358


theorem threshold_m2359 : epeakE 6399 2359 < (1 + (8 / 3) * (2 / 3) ^ 2359) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6399) = (((108 / 125 : ℝ)) ^ 128) ^ 49 * ((108 / 125 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6399) = (((2 / 3 : ℝ)) ^ 128) ^ 49 * ((2 / 3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6399 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2358) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2359) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2360) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2359) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2359 {s : ℕ} (hs : 6399 ≤ s) :
    epeakE s 2359 < (1 + (8 / 3) * (2 / 3) ^ 2359) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2359

theorem dc_neg_of_ge_m2359 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2359)) / 16 + G / (64 * 3 ^ 2359))
        + epeakE s 2359)
    (hs : 6399 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2359


end CollatzConjecture.EPeakDcThresholdsExt294
