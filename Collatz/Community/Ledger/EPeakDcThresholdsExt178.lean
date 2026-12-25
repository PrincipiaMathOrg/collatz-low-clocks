import Collatz.Community.Ledger.EPeakDcThresholdsExt169

-- [lean-e] dc sign thresholds m=1424..1431 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt169; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt178

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1424 : epeakE 3865 1424 < (1 + (8 / 3) * (2 / 3) ^ 1424) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3865) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3865) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3865 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1423) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1424) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1425) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1424) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1424 {s : ℕ} (hs : 3865 ≤ s) :
    epeakE s 1424 < (1 + (8 / 3) * (2 / 3) ^ 1424) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1424

theorem dc_neg_of_ge_m1424 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1424)) / 16 + G / (64 * 3 ^ 1424))
        + epeakE s 1424)
    (hs : 3865 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1424


theorem threshold_m1425 : epeakE 3868 1425 < (1 + (8 / 3) * (2 / 3) ^ 1425) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3868) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3868) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3868 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1424) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1425) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1426) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1425) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1425 {s : ℕ} (hs : 3868 ≤ s) :
    epeakE s 1425 < (1 + (8 / 3) * (2 / 3) ^ 1425) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1425

theorem dc_neg_of_ge_m1425 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1425)) / 16 + G / (64 * 3 ^ 1425))
        + epeakE s 1425)
    (hs : 3868 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1425


theorem threshold_m1426 : epeakE 3871 1426 < (1 + (8 / 3) * (2 / 3) ^ 1426) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3871) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3871) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3871 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1425) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1426) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1427) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1426) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1426 {s : ℕ} (hs : 3871 ≤ s) :
    epeakE s 1426 < (1 + (8 / 3) * (2 / 3) ^ 1426) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1426

theorem dc_neg_of_ge_m1426 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1426)) / 16 + G / (64 * 3 ^ 1426))
        + epeakE s 1426)
    (hs : 3871 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1426


theorem threshold_m1427 : epeakE 3873 1427 < (1 + (8 / 3) * (2 / 3) ^ 1427) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3873) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3873) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3873 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1426) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1427) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1428) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1427) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1427 {s : ℕ} (hs : 3873 ≤ s) :
    epeakE s 1427 < (1 + (8 / 3) * (2 / 3) ^ 1427) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1427

theorem dc_neg_of_ge_m1427 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1427)) / 16 + G / (64 * 3 ^ 1427))
        + epeakE s 1427)
    (hs : 3873 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1427


theorem threshold_m1428 : epeakE 3876 1428 < (1 + (8 / 3) * (2 / 3) ^ 1428) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3876) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3876) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3876 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1427) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1428) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1429) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1428) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1428 {s : ℕ} (hs : 3876 ≤ s) :
    epeakE s 1428 < (1 + (8 / 3) * (2 / 3) ^ 1428) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1428

theorem dc_neg_of_ge_m1428 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1428)) / 16 + G / (64 * 3 ^ 1428))
        + epeakE s 1428)
    (hs : 3876 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1428


theorem threshold_m1429 : epeakE 3879 1429 < (1 + (8 / 3) * (2 / 3) ^ 1429) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3879) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3879) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3879 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1428) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1429) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1430) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1429) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1429 {s : ℕ} (hs : 3879 ≤ s) :
    epeakE s 1429 < (1 + (8 / 3) * (2 / 3) ^ 1429) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1429

theorem dc_neg_of_ge_m1429 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1429)) / 16 + G / (64 * 3 ^ 1429))
        + epeakE s 1429)
    (hs : 3879 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1429


theorem threshold_m1430 : epeakE 3881 1430 < (1 + (8 / 3) * (2 / 3) ^ 1430) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3881) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3881) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3881 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1429) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1430) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1431) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1430) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1430 {s : ℕ} (hs : 3881 ≤ s) :
    epeakE s 1430 < (1 + (8 / 3) * (2 / 3) ^ 1430) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1430

theorem dc_neg_of_ge_m1430 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1430)) / 16 + G / (64 * 3 ^ 1430))
        + epeakE s 1430)
    (hs : 3881 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1430


theorem threshold_m1431 : epeakE 3884 1431 < (1 + (8 / 3) * (2 / 3) ^ 1431) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3884) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3884) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3884 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1430) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1431) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1432) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1431) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1431 {s : ℕ} (hs : 3884 ≤ s) :
    epeakE s 1431 < (1 + (8 / 3) * (2 / 3) ^ 1431) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1431

theorem dc_neg_of_ge_m1431 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1431)) / 16 + G / (64 * 3 ^ 1431))
        + epeakE s 1431)
    (hs : 3884 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1431


end CollatzConjecture.EPeakDcThresholdsExt178
