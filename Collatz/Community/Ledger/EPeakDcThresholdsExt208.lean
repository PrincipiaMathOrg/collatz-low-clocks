import Collatz.Community.Ledger.EPeakDcThresholdsExt198

-- [lean-e] dc sign thresholds m=1664..1671 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt198; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt208

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1664 : epeakE 4516 1664 < (1 + (8 / 3) * (2 / 3) ^ 1664) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4516) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4516) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4516 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1663) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1664) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1665) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1664) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1664 {s : ℕ} (hs : 4516 ≤ s) :
    epeakE s 1664 < (1 + (8 / 3) * (2 / 3) ^ 1664) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1664

theorem dc_neg_of_ge_m1664 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1664)) / 16 + G / (64 * 3 ^ 1664))
        + epeakE s 1664)
    (hs : 4516 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1664


theorem threshold_m1665 : epeakE 4518 1665 < (1 + (8 / 3) * (2 / 3) ^ 1665) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4518) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4518) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4518 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1664) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1665) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1666) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1665) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1665 {s : ℕ} (hs : 4518 ≤ s) :
    epeakE s 1665 < (1 + (8 / 3) * (2 / 3) ^ 1665) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1665

theorem dc_neg_of_ge_m1665 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1665)) / 16 + G / (64 * 3 ^ 1665))
        + epeakE s 1665)
    (hs : 4518 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1665


theorem threshold_m1666 : epeakE 4521 1666 < (1 + (8 / 3) * (2 / 3) ^ 1666) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4521) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4521) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4521 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1665) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1666) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1667) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1666) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1666 {s : ℕ} (hs : 4521 ≤ s) :
    epeakE s 1666 < (1 + (8 / 3) * (2 / 3) ^ 1666) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1666

theorem dc_neg_of_ge_m1666 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1666)) / 16 + G / (64 * 3 ^ 1666))
        + epeakE s 1666)
    (hs : 4521 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1666


theorem threshold_m1667 : epeakE 4524 1667 < (1 + (8 / 3) * (2 / 3) ^ 1667) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4524) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4524) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4524 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1666) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1667) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1668) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1667) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1667 {s : ℕ} (hs : 4524 ≤ s) :
    epeakE s 1667 < (1 + (8 / 3) * (2 / 3) ^ 1667) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1667

theorem dc_neg_of_ge_m1667 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1667)) / 16 + G / (64 * 3 ^ 1667))
        + epeakE s 1667)
    (hs : 4524 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1667


theorem threshold_m1668 : epeakE 4526 1668 < (1 + (8 / 3) * (2 / 3) ^ 1668) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4526) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4526) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4526 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1667) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1668) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1669) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1668) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1668 {s : ℕ} (hs : 4526 ≤ s) :
    epeakE s 1668 < (1 + (8 / 3) * (2 / 3) ^ 1668) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1668

theorem dc_neg_of_ge_m1668 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1668)) / 16 + G / (64 * 3 ^ 1668))
        + epeakE s 1668)
    (hs : 4526 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1668


theorem threshold_m1669 : epeakE 4529 1669 < (1 + (8 / 3) * (2 / 3) ^ 1669) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4529) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4529) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4529 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1668) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1669) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1670) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1669) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1669 {s : ℕ} (hs : 4529 ≤ s) :
    epeakE s 1669 < (1 + (8 / 3) * (2 / 3) ^ 1669) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1669

theorem dc_neg_of_ge_m1669 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1669)) / 16 + G / (64 * 3 ^ 1669))
        + epeakE s 1669)
    (hs : 4529 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1669


theorem threshold_m1670 : epeakE 4532 1670 < (1 + (8 / 3) * (2 / 3) ^ 1670) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4532) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4532) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4532 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1669) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1670) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1671) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1670) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1670 {s : ℕ} (hs : 4532 ≤ s) :
    epeakE s 1670 < (1 + (8 / 3) * (2 / 3) ^ 1670) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1670

theorem dc_neg_of_ge_m1670 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1670)) / 16 + G / (64 * 3 ^ 1670))
        + epeakE s 1670)
    (hs : 4532 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1670


theorem threshold_m1671 : epeakE 4534 1671 < (1 + (8 / 3) * (2 / 3) ^ 1671) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4534) = (((108 / 125 : ℝ)) ^ 128) ^ 35 * ((108 / 125 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4534) = (((2 / 3 : ℝ)) ^ 128) ^ 35 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4534 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1670) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1671) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1672) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1671) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1671 {s : ℕ} (hs : 4534 ≤ s) :
    epeakE s 1671 < (1 + (8 / 3) * (2 / 3) ^ 1671) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1671

theorem dc_neg_of_ge_m1671 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1671)) / 16 + G / (64 * 3 ^ 1671))
        + epeakE s 1671)
    (hs : 4534 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1671


end CollatzConjecture.EPeakDcThresholdsExt208
