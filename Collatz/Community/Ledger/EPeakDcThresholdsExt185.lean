import Collatz.Community.Ledger.EPeakDcThresholdsExt177

-- dc thresholds, importing landed Ext177. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt185

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1480 : epeakE 4017 1480 < (1 + (8 / 3) * (2 / 3) ^ 1480) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4017) = ((((108 / 125 : ℝ))) ^ 128) ^ 31 * (((108 / 125 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4017) = ((((2 / 3 : ℝ))) ^ 128) ^ 31 * (((2 / 3 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4017 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1479) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1480) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1481) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1480) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1480 {s : ℕ} (hs : 4017 ≤ s) :
    epeakE s 1480 < (1 + (8 / 3) * (2 / 3) ^ 1480) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1480
theorem dc_neg_of_ge_m1480 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1480)) / 16 + G / (64 * 3 ^ 1480)) + epeakE s 1480)
    (hs : 4017 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1480


theorem threshold_m1481 : epeakE 4020 1481 < (1 + (8 / 3) * (2 / 3) ^ 1481) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4020) = ((((108 / 125 : ℝ))) ^ 128) ^ 31 * (((108 / 125 : ℝ))) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4020) = ((((2 / 3 : ℝ))) ^ 128) ^ 31 * (((2 / 3 : ℝ))) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4020 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1480) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1481) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1482) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1481) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1481 {s : ℕ} (hs : 4020 ≤ s) :
    epeakE s 1481 < (1 + (8 / 3) * (2 / 3) ^ 1481) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1481
theorem dc_neg_of_ge_m1481 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1481)) / 16 + G / (64 * 3 ^ 1481)) + epeakE s 1481)
    (hs : 4020 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1481


theorem threshold_m1482 : epeakE 4022 1482 < (1 + (8 / 3) * (2 / 3) ^ 1482) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4022) = ((((108 / 125 : ℝ))) ^ 128) ^ 31 * (((108 / 125 : ℝ))) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4022) = ((((2 / 3 : ℝ))) ^ 128) ^ 31 * (((2 / 3 : ℝ))) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4022 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1481) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1482) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1483) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1482) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1482 {s : ℕ} (hs : 4022 ≤ s) :
    epeakE s 1482 < (1 + (8 / 3) * (2 / 3) ^ 1482) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1482
theorem dc_neg_of_ge_m1482 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1482)) / 16 + G / (64 * 3 ^ 1482)) + epeakE s 1482)
    (hs : 4022 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1482


theorem threshold_m1483 : epeakE 4025 1483 < (1 + (8 / 3) * (2 / 3) ^ 1483) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4025) = ((((108 / 125 : ℝ))) ^ 128) ^ 31 * (((108 / 125 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4025) = ((((2 / 3 : ℝ))) ^ 128) ^ 31 * (((2 / 3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4025 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1482) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1483) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1484) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1483) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1483 {s : ℕ} (hs : 4025 ≤ s) :
    epeakE s 1483 < (1 + (8 / 3) * (2 / 3) ^ 1483) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1483
theorem dc_neg_of_ge_m1483 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1483)) / 16 + G / (64 * 3 ^ 1483)) + epeakE s 1483)
    (hs : 4025 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1483


theorem threshold_m1484 : epeakE 4028 1484 < (1 + (8 / 3) * (2 / 3) ^ 1484) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4028) = ((((108 / 125 : ℝ))) ^ 128) ^ 31 * (((108 / 125 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4028) = ((((2 / 3 : ℝ))) ^ 128) ^ 31 * (((2 / 3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4028 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1483) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1484) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1485) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1484) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1484 {s : ℕ} (hs : 4028 ≤ s) :
    epeakE s 1484 < (1 + (8 / 3) * (2 / 3) ^ 1484) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1484
theorem dc_neg_of_ge_m1484 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1484)) / 16 + G / (64 * 3 ^ 1484)) + epeakE s 1484)
    (hs : 4028 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1484


theorem threshold_m1485 : epeakE 4031 1485 < (1 + (8 / 3) * (2 / 3) ^ 1485) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4031) = ((((108 / 125 : ℝ))) ^ 128) ^ 31 * (((108 / 125 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4031) = ((((2 / 3 : ℝ))) ^ 128) ^ 31 * (((2 / 3 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4031 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1484) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1485) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1486) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1485) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1485 {s : ℕ} (hs : 4031 ≤ s) :
    epeakE s 1485 < (1 + (8 / 3) * (2 / 3) ^ 1485) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1485
theorem dc_neg_of_ge_m1485 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1485)) / 16 + G / (64 * 3 ^ 1485)) + epeakE s 1485)
    (hs : 4031 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1485


theorem threshold_m1486 : epeakE 4033 1486 < (1 + (8 / 3) * (2 / 3) ^ 1486) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4033) = ((((108 / 125 : ℝ))) ^ 128) ^ 31 * (((108 / 125 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4033) = ((((2 / 3 : ℝ))) ^ 128) ^ 31 * (((2 / 3 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4033 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1485) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1486) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1487) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1486) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1486 {s : ℕ} (hs : 4033 ≤ s) :
    epeakE s 1486 < (1 + (8 / 3) * (2 / 3) ^ 1486) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1486
theorem dc_neg_of_ge_m1486 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1486)) / 16 + G / (64 * 3 ^ 1486)) + epeakE s 1486)
    (hs : 4033 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1486


theorem threshold_m1487 : epeakE 4036 1487 < (1 + (8 / 3) * (2 / 3) ^ 1487) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4036) = ((((108 / 125 : ℝ))) ^ 128) ^ 31 * (((108 / 125 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4036) = ((((2 / 3 : ℝ))) ^ 128) ^ 31 * (((2 / 3 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4036 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1486) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1487) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1488) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1487) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1487 {s : ℕ} (hs : 4036 ≤ s) :
    epeakE s 1487 < (1 + (8 / 3) * (2 / 3) ^ 1487) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1487
theorem dc_neg_of_ge_m1487 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1487)) / 16 + G / (64 * 3 ^ 1487)) + epeakE s 1487)
    (hs : 4036 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1487


end CollatzConjecture.EPeakDcThresholdsExt185
