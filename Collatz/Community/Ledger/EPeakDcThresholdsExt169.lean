import Collatz.Community.Ledger.EPeakDcThresholdsExt157

-- [lean-e] dc sign thresholds m=1352..1359 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt157; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt169

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1352 : epeakE 3670 1352 < (1 + (8 / 3) * (2 / 3) ^ 1352) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3670) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3670) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3670 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1351) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1352) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1353) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1352) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1352 {s : ℕ} (hs : 3670 ≤ s) :
    epeakE s 1352 < (1 + (8 / 3) * (2 / 3) ^ 1352) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1352

theorem dc_neg_of_ge_m1352 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1352)) / 16 + G / (64 * 3 ^ 1352))
        + epeakE s 1352)
    (hs : 3670 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1352


theorem threshold_m1353 : epeakE 3673 1353 < (1 + (8 / 3) * (2 / 3) ^ 1353) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3673) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3673) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3673 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1352) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1353) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1354) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1353) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1353 {s : ℕ} (hs : 3673 ≤ s) :
    epeakE s 1353 < (1 + (8 / 3) * (2 / 3) ^ 1353) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1353

theorem dc_neg_of_ge_m1353 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1353)) / 16 + G / (64 * 3 ^ 1353))
        + epeakE s 1353)
    (hs : 3673 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1353


theorem threshold_m1354 : epeakE 3676 1354 < (1 + (8 / 3) * (2 / 3) ^ 1354) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3676) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3676) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3676 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1353) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1354) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1355) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1354) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1354 {s : ℕ} (hs : 3676 ≤ s) :
    epeakE s 1354 < (1 + (8 / 3) * (2 / 3) ^ 1354) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1354

theorem dc_neg_of_ge_m1354 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1354)) / 16 + G / (64 * 3 ^ 1354))
        + epeakE s 1354)
    (hs : 3676 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1354


theorem threshold_m1355 : epeakE 3678 1355 < (1 + (8 / 3) * (2 / 3) ^ 1355) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3678) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3678) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3678 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1354) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1355) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1356) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1355) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1355 {s : ℕ} (hs : 3678 ≤ s) :
    epeakE s 1355 < (1 + (8 / 3) * (2 / 3) ^ 1355) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1355

theorem dc_neg_of_ge_m1355 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1355)) / 16 + G / (64 * 3 ^ 1355))
        + epeakE s 1355)
    (hs : 3678 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1355


theorem threshold_m1356 : epeakE 3681 1356 < (1 + (8 / 3) * (2 / 3) ^ 1356) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3681) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3681) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3681 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1355) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1356) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1357) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1356) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1356 {s : ℕ} (hs : 3681 ≤ s) :
    epeakE s 1356 < (1 + (8 / 3) * (2 / 3) ^ 1356) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1356

theorem dc_neg_of_ge_m1356 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1356)) / 16 + G / (64 * 3 ^ 1356))
        + epeakE s 1356)
    (hs : 3681 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1356


theorem threshold_m1357 : epeakE 3684 1357 < (1 + (8 / 3) * (2 / 3) ^ 1357) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3684) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3684) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3684 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1356) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1357) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1358) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1357) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1357 {s : ℕ} (hs : 3684 ≤ s) :
    epeakE s 1357 < (1 + (8 / 3) * (2 / 3) ^ 1357) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1357

theorem dc_neg_of_ge_m1357 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1357)) / 16 + G / (64 * 3 ^ 1357))
        + epeakE s 1357)
    (hs : 3684 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1357


theorem threshold_m1358 : epeakE 3686 1358 < (1 + (8 / 3) * (2 / 3) ^ 1358) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3686) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3686) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3686 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1357) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1358) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1359) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1358) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1358 {s : ℕ} (hs : 3686 ≤ s) :
    epeakE s 1358 < (1 + (8 / 3) * (2 / 3) ^ 1358) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1358

theorem dc_neg_of_ge_m1358 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1358)) / 16 + G / (64 * 3 ^ 1358))
        + epeakE s 1358)
    (hs : 3686 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1358


theorem threshold_m1359 : epeakE 3689 1359 < (1 + (8 / 3) * (2 / 3) ^ 1359) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3689) = (((108 / 125 : ℝ)) ^ 128) ^ 28 * ((108 / 125 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3689) = (((2 / 3 : ℝ)) ^ 128) ^ 28 * ((2 / 3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3689 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1358) = (((2 : ℝ)) ^ 128) ^ 10 * ((2 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1359) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1360) = (((3 : ℝ)) ^ 128) ^ 10 * ((3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1359) = (((2 / 3 : ℝ)) ^ 128) ^ 10 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1359 {s : ℕ} (hs : 3689 ≤ s) :
    epeakE s 1359 < (1 + (8 / 3) * (2 / 3) ^ 1359) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1359

theorem dc_neg_of_ge_m1359 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1359)) / 16 + G / (64 * 3 ^ 1359))
        + epeakE s 1359)
    (hs : 3689 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1359


end CollatzConjecture.EPeakDcThresholdsExt169
