import Collatz.Community.Ledger.EPeakDcThresholdsExt293

-- [lean-e] dc sign thresholds m=2408..2415 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt293; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt301

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2408 : epeakE 6531 2408 < (1 + (8 / 3) * (2 / 3) ^ 2408) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6531) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6531) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6531 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2407) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2408) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2409) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2408) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2408 {s : ℕ} (hs : 6531 ≤ s) :
    epeakE s 2408 < (1 + (8 / 3) * (2 / 3) ^ 2408) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2408

theorem dc_neg_of_ge_m2408 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2408)) / 16 + G / (64 * 3 ^ 2408))
        + epeakE s 2408)
    (hs : 6531 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2408


theorem threshold_m2409 : epeakE 6534 2409 < (1 + (8 / 3) * (2 / 3) ^ 2409) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6534) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6534) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6534 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2408) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2409) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2410) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2409) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2409 {s : ℕ} (hs : 6534 ≤ s) :
    epeakE s 2409 < (1 + (8 / 3) * (2 / 3) ^ 2409) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2409

theorem dc_neg_of_ge_m2409 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2409)) / 16 + G / (64 * 3 ^ 2409))
        + epeakE s 2409)
    (hs : 6534 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2409


theorem threshold_m2410 : epeakE 6537 2410 < (1 + (8 / 3) * (2 / 3) ^ 2410) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6537) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6537) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6537 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2409) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2410) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2411) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2410) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2410 {s : ℕ} (hs : 6537 ≤ s) :
    epeakE s 2410 < (1 + (8 / 3) * (2 / 3) ^ 2410) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2410

theorem dc_neg_of_ge_m2410 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2410)) / 16 + G / (64 * 3 ^ 2410))
        + epeakE s 2410)
    (hs : 6537 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2410


theorem threshold_m2411 : epeakE 6540 2411 < (1 + (8 / 3) * (2 / 3) ^ 2411) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6540) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6540) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6540 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2410) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2411) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2412) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2411) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2411 {s : ℕ} (hs : 6540 ≤ s) :
    epeakE s 2411 < (1 + (8 / 3) * (2 / 3) ^ 2411) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2411

theorem dc_neg_of_ge_m2411 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2411)) / 16 + G / (64 * 3 ^ 2411))
        + epeakE s 2411)
    (hs : 6540 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2411


theorem threshold_m2412 : epeakE 6542 2412 < (1 + (8 / 3) * (2 / 3) ^ 2412) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6542) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6542) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6542 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2411) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2412) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2413) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2412) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2412 {s : ℕ} (hs : 6542 ≤ s) :
    epeakE s 2412 < (1 + (8 / 3) * (2 / 3) ^ 2412) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2412

theorem dc_neg_of_ge_m2412 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2412)) / 16 + G / (64 * 3 ^ 2412))
        + epeakE s 2412)
    (hs : 6542 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2412


theorem threshold_m2413 : epeakE 6545 2413 < (1 + (8 / 3) * (2 / 3) ^ 2413) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6545) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6545) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6545 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2412) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2413) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2414) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2413) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2413 {s : ℕ} (hs : 6545 ≤ s) :
    epeakE s 2413 < (1 + (8 / 3) * (2 / 3) ^ 2413) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2413

theorem dc_neg_of_ge_m2413 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2413)) / 16 + G / (64 * 3 ^ 2413))
        + epeakE s 2413)
    (hs : 6545 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2413


theorem threshold_m2414 : epeakE 6548 2414 < (1 + (8 / 3) * (2 / 3) ^ 2414) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6548) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6548) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6548 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2413) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2414) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2415) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2414) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2414 {s : ℕ} (hs : 6548 ≤ s) :
    epeakE s 2414 < (1 + (8 / 3) * (2 / 3) ^ 2414) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2414

theorem dc_neg_of_ge_m2414 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2414)) / 16 + G / (64 * 3 ^ 2414))
        + epeakE s 2414)
    (hs : 6548 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2414


theorem threshold_m2415 : epeakE 6550 2415 < (1 + (8 / 3) * (2 / 3) ^ 2415) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6550) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6550) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6550 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2414) = (((2 : ℝ)) ^ 128) ^ 18 * ((2 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2415) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2416) = (((3 : ℝ)) ^ 128) ^ 18 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2415) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2415 {s : ℕ} (hs : 6550 ≤ s) :
    epeakE s 2415 < (1 + (8 / 3) * (2 / 3) ^ 2415) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2415

theorem dc_neg_of_ge_m2415 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2415)) / 16 + G / (64 * 3 ^ 2415))
        + epeakE s 2415)
    (hs : 6550 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2415


end CollatzConjecture.EPeakDcThresholdsExt301
