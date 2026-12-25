import Collatz.Community.Ledger.EPeakDcThresholdsExt84

-- [lean-e] dc sign thresholds m=696..703 (minimal s1 as stated in part,
-- exact-verified pattern), all-s corollaries and dc_neg consumers.
-- Importing landed EPeakDcThresholdsExt84 (Ext86 not yet landed; proof
-- uses only epeakE + Ext2 lemmas, precedent Ext72).
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt87

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m696 : epeakE 1893 696 < (1 + (8 / 3) * (2 / 3) ^ 696) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1893) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1893) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1893 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 695) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 696) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 697) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 696) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m696 {s : ℕ} (hs : 1893 ≤ s) :
    epeakE s 696 < (1 + (8 / 3) * (2 / 3) ^ 696) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m696

theorem dc_neg_of_ge_m696 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 696)) / 16 + G / (64 * 3 ^ 696))
        + epeakE s 696)
    (hs : 1893 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m696


theorem threshold_m697 : epeakE 1895 697 < (1 + (8 / 3) * (2 / 3) ^ 697) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1895) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1895) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1895 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 696) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 697) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 698) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 697) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m697 {s : ℕ} (hs : 1895 ≤ s) :
    epeakE s 697 < (1 + (8 / 3) * (2 / 3) ^ 697) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m697

theorem dc_neg_of_ge_m697 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 697)) / 16 + G / (64 * 3 ^ 697))
        + epeakE s 697)
    (hs : 1895 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m697


theorem threshold_m698 : epeakE 1898 698 < (1 + (8 / 3) * (2 / 3) ^ 698) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1898) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1898) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1898 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 697) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 698) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 699) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 698) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m698 {s : ℕ} (hs : 1898 ≤ s) :
    epeakE s 698 < (1 + (8 / 3) * (2 / 3) ^ 698) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m698

theorem dc_neg_of_ge_m698 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 698)) / 16 + G / (64 * 3 ^ 698))
        + epeakE s 698)
    (hs : 1898 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m698


theorem threshold_m699 : epeakE 1901 699 < (1 + (8 / 3) * (2 / 3) ^ 699) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1901) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1901) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1901 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 698) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 699) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 700) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 699) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m699 {s : ℕ} (hs : 1901 ≤ s) :
    epeakE s 699 < (1 + (8 / 3) * (2 / 3) ^ 699) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m699

theorem dc_neg_of_ge_m699 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 699)) / 16 + G / (64 * 3 ^ 699))
        + epeakE s 699)
    (hs : 1901 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m699


theorem threshold_m700 : epeakE 1904 700 < (1 + (8 / 3) * (2 / 3) ^ 700) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1904) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1904) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1904 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 699) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 700) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 701) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 700) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m700 {s : ℕ} (hs : 1904 ≤ s) :
    epeakE s 700 < (1 + (8 / 3) * (2 / 3) ^ 700) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m700

theorem dc_neg_of_ge_m700 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 700)) / 16 + G / (64 * 3 ^ 700))
        + epeakE s 700)
    (hs : 1904 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m700


theorem threshold_m701 : epeakE 1906 701 < (1 + (8 / 3) * (2 / 3) ^ 701) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1906) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1906) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1906 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 700) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 701) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 702) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 701) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m701 {s : ℕ} (hs : 1906 ≤ s) :
    epeakE s 701 < (1 + (8 / 3) * (2 / 3) ^ 701) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m701

theorem dc_neg_of_ge_m701 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 701)) / 16 + G / (64 * 3 ^ 701))
        + epeakE s 701)
    (hs : 1906 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m701


theorem threshold_m702 : epeakE 1909 702 < (1 + (8 / 3) * (2 / 3) ^ 702) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1909) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1909) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1909 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 701) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 702) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 703) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 702) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m702 {s : ℕ} (hs : 1909 ≤ s) :
    epeakE s 702 < (1 + (8 / 3) * (2 / 3) ^ 702) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m702

theorem dc_neg_of_ge_m702 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 702)) / 16 + G / (64 * 3 ^ 702))
        + epeakE s 702)
    (hs : 1909 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m702


theorem threshold_m703 : epeakE 1912 703 < (1 + (8 / 3) * (2 / 3) ^ 703) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1912) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1912) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1912 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 702) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 703) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 704) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 703) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m703 {s : ℕ} (hs : 1912 ≤ s) :
    epeakE s 703 < (1 + (8 / 3) * (2 / 3) ^ 703) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m703

theorem dc_neg_of_ge_m703 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 703)) / 16 + G / (64 * 3 ^ 703))
        + epeakE s 703)
    (hs : 1912 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m703


end CollatzConjecture.EPeakDcThresholdsExt87
