import Collatz.Community.Ledger.EPeakDcThresholdsExt178

-- [lean-e] dc sign thresholds m=1488..1495 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt178; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt186

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1488 : epeakE 4039 1488 < (1 + (8 / 3) * (2 / 3) ^ 1488) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4039) = (((108 / 125 : ℝ)) ^ 128) ^ 31 * ((108 / 125 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4039) = (((2 / 3 : ℝ)) ^ 128) ^ 31 * ((2 / 3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4039 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1487) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1488) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1489) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1488) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1488 {s : ℕ} (hs : 4039 ≤ s) :
    epeakE s 1488 < (1 + (8 / 3) * (2 / 3) ^ 1488) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1488

theorem dc_neg_of_ge_m1488 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1488)) / 16 + G / (64 * 3 ^ 1488))
        + epeakE s 1488)
    (hs : 4039 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1488


theorem threshold_m1489 : epeakE 4041 1489 < (1 + (8 / 3) * (2 / 3) ^ 1489) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4041) = (((108 / 125 : ℝ)) ^ 128) ^ 31 * ((108 / 125 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4041) = (((2 / 3 : ℝ)) ^ 128) ^ 31 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4041 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1488) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1489) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1490) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1489) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1489 {s : ℕ} (hs : 4041 ≤ s) :
    epeakE s 1489 < (1 + (8 / 3) * (2 / 3) ^ 1489) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1489

theorem dc_neg_of_ge_m1489 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1489)) / 16 + G / (64 * 3 ^ 1489))
        + epeakE s 1489)
    (hs : 4041 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1489


theorem threshold_m1490 : epeakE 4044 1490 < (1 + (8 / 3) * (2 / 3) ^ 1490) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4044) = (((108 / 125 : ℝ)) ^ 128) ^ 31 * ((108 / 125 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4044) = (((2 / 3 : ℝ)) ^ 128) ^ 31 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4044 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1489) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1490) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1491) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1490) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1490 {s : ℕ} (hs : 4044 ≤ s) :
    epeakE s 1490 < (1 + (8 / 3) * (2 / 3) ^ 1490) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1490

theorem dc_neg_of_ge_m1490 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1490)) / 16 + G / (64 * 3 ^ 1490))
        + epeakE s 1490)
    (hs : 4044 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1490


theorem threshold_m1491 : epeakE 4047 1491 < (1 + (8 / 3) * (2 / 3) ^ 1491) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4047) = (((108 / 125 : ℝ)) ^ 128) ^ 31 * ((108 / 125 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4047) = (((2 / 3 : ℝ)) ^ 128) ^ 31 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4047 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1490) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1491) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1492) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1491) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1491 {s : ℕ} (hs : 4047 ≤ s) :
    epeakE s 1491 < (1 + (8 / 3) * (2 / 3) ^ 1491) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1491

theorem dc_neg_of_ge_m1491 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1491)) / 16 + G / (64 * 3 ^ 1491))
        + epeakE s 1491)
    (hs : 4047 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1491


theorem threshold_m1492 : epeakE 4049 1492 < (1 + (8 / 3) * (2 / 3) ^ 1492) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4049) = (((108 / 125 : ℝ)) ^ 128) ^ 31 * ((108 / 125 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4049) = (((2 / 3 : ℝ)) ^ 128) ^ 31 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4049 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1491) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1492) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1493) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1492) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1492 {s : ℕ} (hs : 4049 ≤ s) :
    epeakE s 1492 < (1 + (8 / 3) * (2 / 3) ^ 1492) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1492

theorem dc_neg_of_ge_m1492 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1492)) / 16 + G / (64 * 3 ^ 1492))
        + epeakE s 1492)
    (hs : 4049 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1492


theorem threshold_m1493 : epeakE 4052 1493 < (1 + (8 / 3) * (2 / 3) ^ 1493) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4052) = (((108 / 125 : ℝ)) ^ 128) ^ 31 * ((108 / 125 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4052) = (((2 / 3 : ℝ)) ^ 128) ^ 31 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4052 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1492) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1493) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1494) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1493) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1493 {s : ℕ} (hs : 4052 ≤ s) :
    epeakE s 1493 < (1 + (8 / 3) * (2 / 3) ^ 1493) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1493

theorem dc_neg_of_ge_m1493 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1493)) / 16 + G / (64 * 3 ^ 1493))
        + epeakE s 1493)
    (hs : 4052 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1493


theorem threshold_m1494 : epeakE 4055 1494 < (1 + (8 / 3) * (2 / 3) ^ 1494) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4055) = (((108 / 125 : ℝ)) ^ 128) ^ 31 * ((108 / 125 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4055) = (((2 / 3 : ℝ)) ^ 128) ^ 31 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4055 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1493) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1494) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1495) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1494) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1494 {s : ℕ} (hs : 4055 ≤ s) :
    epeakE s 1494 < (1 + (8 / 3) * (2 / 3) ^ 1494) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1494

theorem dc_neg_of_ge_m1494 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1494)) / 16 + G / (64 * 3 ^ 1494))
        + epeakE s 1494)
    (hs : 4055 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1494


theorem threshold_m1495 : epeakE 4058 1495 < (1 + (8 / 3) * (2 / 3) ^ 1495) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4058) = (((108 / 125 : ℝ)) ^ 128) ^ 31 * ((108 / 125 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4058) = (((2 / 3 : ℝ)) ^ 128) ^ 31 * ((2 / 3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4058 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1494) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1495) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1496) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1495) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1495 {s : ℕ} (hs : 4058 ≤ s) :
    epeakE s 1495 < (1 + (8 / 3) * (2 / 3) ^ 1495) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1495

theorem dc_neg_of_ge_m1495 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1495)) / 16 + G / (64 * 3 ^ 1495))
        + epeakE s 1495)
    (hs : 4058 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1495


end CollatzConjecture.EPeakDcThresholdsExt186
