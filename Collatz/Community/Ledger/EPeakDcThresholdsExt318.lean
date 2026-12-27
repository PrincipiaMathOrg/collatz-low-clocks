import Collatz.Community.Ledger.EPeakDcThresholdsExt311

-- dc thresholds, importing landed Ext311. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt318

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2544 : epeakE 6900 2544 < (1 + (8 / 3) * (2 / 3) ^ 2544) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6900) = ((((108 / 125 : ℝ))) ^ 128) ^ 53 * (((108 / 125 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6900) = ((((2 / 3 : ℝ))) ^ 128) ^ 53 * (((2 / 3 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6900 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2543) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2544) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2545) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2544) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2544 {s : ℕ} (hs : 6900 ≤ s) :
    epeakE s 2544 < (1 + (8 / 3) * (2 / 3) ^ 2544) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2544
theorem dc_neg_of_ge_m2544 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2544)) / 16 + G / (64 * 3 ^ 2544)) + epeakE s 2544)
    (hs : 6900 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2544


theorem threshold_m2545 : epeakE 6903 2545 < (1 + (8 / 3) * (2 / 3) ^ 2545) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6903) = ((((108 / 125 : ℝ))) ^ 128) ^ 53 * (((108 / 125 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6903) = ((((2 / 3 : ℝ))) ^ 128) ^ 53 * (((2 / 3 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6903 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2544) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2545) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2546) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2545) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2545 {s : ℕ} (hs : 6903 ≤ s) :
    epeakE s 2545 < (1 + (8 / 3) * (2 / 3) ^ 2545) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2545
theorem dc_neg_of_ge_m2545 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2545)) / 16 + G / (64 * 3 ^ 2545)) + epeakE s 2545)
    (hs : 6903 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2545


theorem threshold_m2546 : epeakE 6905 2546 < (1 + (8 / 3) * (2 / 3) ^ 2546) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6905) = ((((108 / 125 : ℝ))) ^ 128) ^ 53 * (((108 / 125 : ℝ))) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6905) = ((((2 / 3 : ℝ))) ^ 128) ^ 53 * (((2 / 3 : ℝ))) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6905 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2545) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2546) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2547) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2546) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2546 {s : ℕ} (hs : 6905 ≤ s) :
    epeakE s 2546 < (1 + (8 / 3) * (2 / 3) ^ 2546) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2546
theorem dc_neg_of_ge_m2546 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2546)) / 16 + G / (64 * 3 ^ 2546)) + epeakE s 2546)
    (hs : 6905 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2546


theorem threshold_m2547 : epeakE 6908 2547 < (1 + (8 / 3) * (2 / 3) ^ 2547) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6908) = ((((108 / 125 : ℝ))) ^ 128) ^ 53 * (((108 / 125 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6908) = ((((2 / 3 : ℝ))) ^ 128) ^ 53 * (((2 / 3 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6908 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2546) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2547) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2548) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2547) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2547 {s : ℕ} (hs : 6908 ≤ s) :
    epeakE s 2547 < (1 + (8 / 3) * (2 / 3) ^ 2547) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2547
theorem dc_neg_of_ge_m2547 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2547)) / 16 + G / (64 * 3 ^ 2547)) + epeakE s 2547)
    (hs : 6908 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2547


theorem threshold_m2548 : epeakE 6911 2548 < (1 + (8 / 3) * (2 / 3) ^ 2548) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6911) = ((((108 / 125 : ℝ))) ^ 128) ^ 53 * (((108 / 125 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6911) = ((((2 / 3 : ℝ))) ^ 128) ^ 53 * (((2 / 3 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6911 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2547) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2548) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2549) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2548) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2548 {s : ℕ} (hs : 6911 ≤ s) :
    epeakE s 2548 < (1 + (8 / 3) * (2 / 3) ^ 2548) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2548
theorem dc_neg_of_ge_m2548 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2548)) / 16 + G / (64 * 3 ^ 2548)) + epeakE s 2548)
    (hs : 6911 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2548


theorem threshold_m2549 : epeakE 6913 2549 < (1 + (8 / 3) * (2 / 3) ^ 2549) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6913) = ((((108 / 125 : ℝ))) ^ 128) ^ 54 * (((108 / 125 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6913) = ((((2 / 3 : ℝ))) ^ 128) ^ 54 * (((2 / 3 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6913 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2548) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2549) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2550) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2549) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2549 {s : ℕ} (hs : 6913 ≤ s) :
    epeakE s 2549 < (1 + (8 / 3) * (2 / 3) ^ 2549) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2549
theorem dc_neg_of_ge_m2549 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2549)) / 16 + G / (64 * 3 ^ 2549)) + epeakE s 2549)
    (hs : 6913 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2549


theorem threshold_m2550 : epeakE 6916 2550 < (1 + (8 / 3) * (2 / 3) ^ 2550) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6916) = ((((108 / 125 : ℝ))) ^ 128) ^ 54 * (((108 / 125 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6916) = ((((2 / 3 : ℝ))) ^ 128) ^ 54 * (((2 / 3 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6916 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2549) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2550) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2551) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2550) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2550 {s : ℕ} (hs : 6916 ≤ s) :
    epeakE s 2550 < (1 + (8 / 3) * (2 / 3) ^ 2550) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2550
theorem dc_neg_of_ge_m2550 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2550)) / 16 + G / (64 * 3 ^ 2550)) + epeakE s 2550)
    (hs : 6916 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2550


theorem threshold_m2551 : epeakE 6919 2551 < (1 + (8 / 3) * (2 / 3) ^ 2551) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 6919) = ((((108 / 125 : ℝ))) ^ 128) ^ 54 * (((108 / 125 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 6919) = ((((2 / 3 : ℝ))) ^ 128) ^ 54 * (((2 / 3 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6919 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2550) = ((((2 : ℝ))) ^ 128) ^ 19 * (((2 : ℝ))) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2551) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2552) = ((((3 : ℝ))) ^ 128) ^ 19 * (((3 : ℝ))) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2551) = ((((2 / 3 : ℝ))) ^ 128) ^ 19 * (((2 / 3 : ℝ))) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2551 {s : ℕ} (hs : 6919 ≤ s) :
    epeakE s 2551 < (1 + (8 / 3) * (2 / 3) ^ 2551) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2551
theorem dc_neg_of_ge_m2551 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2551)) / 16 + G / (64 * 3 ^ 2551)) + epeakE s 2551)
    (hs : 6919 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2551


end CollatzConjecture.EPeakDcThresholdsExt318
