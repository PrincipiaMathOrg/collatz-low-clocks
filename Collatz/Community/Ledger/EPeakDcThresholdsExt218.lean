import Collatz.Community.Ledger.EPeakDcThresholdsExt208

-- [lean-e] dc sign thresholds m=1744..1751 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt208; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt218

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1744 : epeakE 4732 1744 < (1 + (8 / 3) * (2 / 3) ^ 1744) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4732) = (((108 / 125 : ℝ)) ^ 128) ^ 36 * ((108 / 125 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4732) = (((2 / 3 : ℝ)) ^ 128) ^ 36 * ((2 / 3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4732 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1743) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1744) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1745) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1744) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1744 {s : ℕ} (hs : 4732 ≤ s) :
    epeakE s 1744 < (1 + (8 / 3) * (2 / 3) ^ 1744) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1744

theorem dc_neg_of_ge_m1744 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1744)) / 16 + G / (64 * 3 ^ 1744))
        + epeakE s 1744)
    (hs : 4732 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1744


theorem threshold_m1745 : epeakE 4735 1745 < (1 + (8 / 3) * (2 / 3) ^ 1745) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4735) = (((108 / 125 : ℝ)) ^ 128) ^ 36 * ((108 / 125 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4735) = (((2 / 3 : ℝ)) ^ 128) ^ 36 * ((2 / 3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4735 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1744) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1745) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1746) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1745) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1745 {s : ℕ} (hs : 4735 ≤ s) :
    epeakE s 1745 < (1 + (8 / 3) * (2 / 3) ^ 1745) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1745

theorem dc_neg_of_ge_m1745 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1745)) / 16 + G / (64 * 3 ^ 1745))
        + epeakE s 1745)
    (hs : 4735 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1745


theorem threshold_m1746 : epeakE 4738 1746 < (1 + (8 / 3) * (2 / 3) ^ 1746) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4738) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4738) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4738 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1745) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1746) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1747) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1746) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1746 {s : ℕ} (hs : 4738 ≤ s) :
    epeakE s 1746 < (1 + (8 / 3) * (2 / 3) ^ 1746) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1746

theorem dc_neg_of_ge_m1746 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1746)) / 16 + G / (64 * 3 ^ 1746))
        + epeakE s 1746)
    (hs : 4738 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1746


theorem threshold_m1747 : epeakE 4740 1747 < (1 + (8 / 3) * (2 / 3) ^ 1747) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4740) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4740) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4740 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1746) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1747) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1748) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1747) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1747 {s : ℕ} (hs : 4740 ≤ s) :
    epeakE s 1747 < (1 + (8 / 3) * (2 / 3) ^ 1747) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1747

theorem dc_neg_of_ge_m1747 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1747)) / 16 + G / (64 * 3 ^ 1747))
        + epeakE s 1747)
    (hs : 4740 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1747


theorem threshold_m1748 : epeakE 4743 1748 < (1 + (8 / 3) * (2 / 3) ^ 1748) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4743) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4743) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4743 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1747) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1748) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1749) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1748) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1748 {s : ℕ} (hs : 4743 ≤ s) :
    epeakE s 1748 < (1 + (8 / 3) * (2 / 3) ^ 1748) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1748

theorem dc_neg_of_ge_m1748 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1748)) / 16 + G / (64 * 3 ^ 1748))
        + epeakE s 1748)
    (hs : 4743 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1748


theorem threshold_m1749 : epeakE 4746 1749 < (1 + (8 / 3) * (2 / 3) ^ 1749) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4746) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4746) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4746 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1748) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1749) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1750) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1749) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1749 {s : ℕ} (hs : 4746 ≤ s) :
    epeakE s 1749 < (1 + (8 / 3) * (2 / 3) ^ 1749) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1749

theorem dc_neg_of_ge_m1749 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1749)) / 16 + G / (64 * 3 ^ 1749))
        + epeakE s 1749)
    (hs : 4746 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1749


theorem threshold_m1750 : epeakE 4749 1750 < (1 + (8 / 3) * (2 / 3) ^ 1750) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4749) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4749) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4749 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1749) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1750) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1751) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1750) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1750 {s : ℕ} (hs : 4749 ≤ s) :
    epeakE s 1750 < (1 + (8 / 3) * (2 / 3) ^ 1750) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1750

theorem dc_neg_of_ge_m1750 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1750)) / 16 + G / (64 * 3 ^ 1750))
        + epeakE s 1750)
    (hs : 4749 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1750


theorem threshold_m1751 : epeakE 4751 1751 < (1 + (8 / 3) * (2 / 3) ^ 1751) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4751) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4751) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4751 + 2)) = ((2 : ℝ) ^ 128) ^ 37 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1750) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1751) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1752) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1751) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1751 {s : ℕ} (hs : 4751 ≤ s) :
    epeakE s 1751 < (1 + (8 / 3) * (2 / 3) ^ 1751) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1751

theorem dc_neg_of_ge_m1751 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1751)) / 16 + G / (64 * 3 ^ 1751))
        + epeakE s 1751)
    (hs : 4751 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1751


end CollatzConjecture.EPeakDcThresholdsExt218
