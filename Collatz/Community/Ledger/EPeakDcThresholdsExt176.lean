import Collatz.Community.Ledger.EPeakDcThresholdsExt172

/- [lean-e] dc sign thresholds m=1408..1415 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt172; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt176

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1408 : epeakE 3822 1408 < (1 + (8 / 3) * (2 / 3) ^ 1408) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3822) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3822) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3822 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1407) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1408) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1409) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1408) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1408 {s : ℕ} (hs : 3822 ≤ s) :
    epeakE s 1408 < (1 + (8 / 3) * (2 / 3) ^ 1408) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1408

theorem dc_neg_of_ge_m1408 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1408)) / 16 + G / (64 * 3 ^ 1408))
        + epeakE s 1408)
    (hs : 3822 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1408

theorem threshold_m1409 : epeakE 3825 1409 < (1 + (8 / 3) * (2 / 3) ^ 1409) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3825) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3825) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3825 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1408) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1409) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1410) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1409) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1409 {s : ℕ} (hs : 3825 ≤ s) :
    epeakE s 1409 < (1 + (8 / 3) * (2 / 3) ^ 1409) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1409

theorem dc_neg_of_ge_m1409 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1409)) / 16 + G / (64 * 3 ^ 1409))
        + epeakE s 1409)
    (hs : 3825 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1409

theorem threshold_m1410 : epeakE 3827 1410 < (1 + (8 / 3) * (2 / 3) ^ 1410) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3827) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3827) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3827 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1409) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1410) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1411) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1410) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1410 {s : ℕ} (hs : 3827 ≤ s) :
    epeakE s 1410 < (1 + (8 / 3) * (2 / 3) ^ 1410) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1410

theorem dc_neg_of_ge_m1410 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1410)) / 16 + G / (64 * 3 ^ 1410))
        + epeakE s 1410)
    (hs : 3827 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1410

theorem threshold_m1411 : epeakE 3830 1411 < (1 + (8 / 3) * (2 / 3) ^ 1411) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3830) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3830) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3830 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1410) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1411) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1412) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1411) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1411 {s : ℕ} (hs : 3830 ≤ s) :
    epeakE s 1411 < (1 + (8 / 3) * (2 / 3) ^ 1411) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1411

theorem dc_neg_of_ge_m1411 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1411)) / 16 + G / (64 * 3 ^ 1411))
        + epeakE s 1411)
    (hs : 3830 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1411

theorem threshold_m1412 : epeakE 3833 1412 < (1 + (8 / 3) * (2 / 3) ^ 1412) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3833) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3833) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3833 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1411) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1412) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1413) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1412) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1412 {s : ℕ} (hs : 3833 ≤ s) :
    epeakE s 1412 < (1 + (8 / 3) * (2 / 3) ^ 1412) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1412

theorem dc_neg_of_ge_m1412 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1412)) / 16 + G / (64 * 3 ^ 1412))
        + epeakE s 1412)
    (hs : 3833 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1412

theorem threshold_m1413 : epeakE 3835 1413 < (1 + (8 / 3) * (2 / 3) ^ 1413) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3835) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3835) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3835 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1412) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1413) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1414) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1413) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1413 {s : ℕ} (hs : 3835 ≤ s) :
    epeakE s 1413 < (1 + (8 / 3) * (2 / 3) ^ 1413) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1413

theorem dc_neg_of_ge_m1413 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1413)) / 16 + G / (64 * 3 ^ 1413))
        + epeakE s 1413)
    (hs : 3835 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1413

theorem threshold_m1414 : epeakE 3838 1414 < (1 + (8 / 3) * (2 / 3) ^ 1414) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3838) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3838) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3838 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1413) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1414) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1415) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1414) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1414 {s : ℕ} (hs : 3838 ≤ s) :
    epeakE s 1414 < (1 + (8 / 3) * (2 / 3) ^ 1414) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1414

theorem dc_neg_of_ge_m1414 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1414)) / 16 + G / (64 * 3 ^ 1414))
        + epeakE s 1414)
    (hs : 3838 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1414

theorem threshold_m1415 : epeakE 3841 1415 < (1 + (8 / 3) * (2 / 3) ^ 1415) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3841) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3841) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3841 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1414) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1415) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1416) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1415) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1415 {s : ℕ} (hs : 3841 ≤ s) :
    epeakE s 1415 < (1 + (8 / 3) * (2 / 3) ^ 1415) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1415

theorem dc_neg_of_ge_m1415 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1415)) / 16 + G / (64 * 3 ^ 1415))
        + epeakE s 1415)
    (hs : 3841 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1415

end CollatzConjecture.EPeakDcThresholdsExt176
