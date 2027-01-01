import Collatz.Community.Ledger.EPeakDcThresholdsExt81

-- [lean-e] dc sign thresholds m=672..679 (minimal s1 as stated in part,
-- exact-verified pattern), all-s corollaries and dc_neg consumers.
-- Importing landed EPeakDcThresholdsExt81 (Ext83 not yet landed; proof
-- uses only epeakE + Ext2 lemmas, precedent Ext72).
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt84

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m672 : epeakE 1828 672 < (1 + (8 / 3) * (2 / 3) ^ 672) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1828) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1828) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1828 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 671) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 672) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 673) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 672) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m672 {s : ℕ} (hs : 1828 ≤ s) :
    epeakE s 672 < (1 + (8 / 3) * (2 / 3) ^ 672) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m672

theorem dc_neg_of_ge_m672 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 672)) / 16 + G / (64 * 3 ^ 672))
        + epeakE s 672)
    (hs : 1828 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m672


theorem threshold_m673 : epeakE 1830 673 < (1 + (8 / 3) * (2 / 3) ^ 673) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1830) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1830) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1830 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 672) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 673) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 674) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 673) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m673 {s : ℕ} (hs : 1830 ≤ s) :
    epeakE s 673 < (1 + (8 / 3) * (2 / 3) ^ 673) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m673

theorem dc_neg_of_ge_m673 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 673)) / 16 + G / (64 * 3 ^ 673))
        + epeakE s 673)
    (hs : 1830 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m673


theorem threshold_m674 : epeakE 1833 674 < (1 + (8 / 3) * (2 / 3) ^ 674) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1833) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1833) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1833 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 673) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 674) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 675) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 674) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m674 {s : ℕ} (hs : 1833 ≤ s) :
    epeakE s 674 < (1 + (8 / 3) * (2 / 3) ^ 674) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m674

theorem dc_neg_of_ge_m674 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 674)) / 16 + G / (64 * 3 ^ 674))
        + epeakE s 674)
    (hs : 1833 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m674


theorem threshold_m675 : epeakE 1836 675 < (1 + (8 / 3) * (2 / 3) ^ 675) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1836) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1836) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1836 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 674) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 675) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 676) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 675) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m675 {s : ℕ} (hs : 1836 ≤ s) :
    epeakE s 675 < (1 + (8 / 3) * (2 / 3) ^ 675) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m675

theorem dc_neg_of_ge_m675 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 675)) / 16 + G / (64 * 3 ^ 675))
        + epeakE s 675)
    (hs : 1836 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m675


theorem threshold_m676 : epeakE 1839 676 < (1 + (8 / 3) * (2 / 3) ^ 676) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1839) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1839) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1839 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 675) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 676) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 677) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 676) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m676 {s : ℕ} (hs : 1839 ≤ s) :
    epeakE s 676 < (1 + (8 / 3) * (2 / 3) ^ 676) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m676

theorem dc_neg_of_ge_m676 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 676)) / 16 + G / (64 * 3 ^ 676))
        + epeakE s 676)
    (hs : 1839 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m676


theorem threshold_m677 : epeakE 1841 677 < (1 + (8 / 3) * (2 / 3) ^ 677) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1841) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1841) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1841 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 676) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 677) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 678) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 677) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m677 {s : ℕ} (hs : 1841 ≤ s) :
    epeakE s 677 < (1 + (8 / 3) * (2 / 3) ^ 677) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m677

theorem dc_neg_of_ge_m677 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 677)) / 16 + G / (64 * 3 ^ 677))
        + epeakE s 677)
    (hs : 1841 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m677


theorem threshold_m678 : epeakE 1844 678 < (1 + (8 / 3) * (2 / 3) ^ 678) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1844) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1844) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1844 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 677) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 678) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 679) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 678) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m678 {s : ℕ} (hs : 1844 ≤ s) :
    epeakE s 678 < (1 + (8 / 3) * (2 / 3) ^ 678) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m678

theorem dc_neg_of_ge_m678 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 678)) / 16 + G / (64 * 3 ^ 678))
        + epeakE s 678)
    (hs : 1844 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m678


theorem threshold_m679 : epeakE 1847 679 < (1 + (8 / 3) * (2 / 3) ^ 679) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1847) = (((108 / 125 : ℝ)) ^ 128) ^ 14 * ((108 / 125 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1847) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1847 + 2)) = ((2 : ℝ) ^ 128) ^ 14 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 678) = (((2 : ℝ)) ^ 128) ^ 5 * ((2 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 679) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 680) = (((3 : ℝ)) ^ 128) ^ 5 * ((3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 679) = (((2 / 3 : ℝ)) ^ 128) ^ 5 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m679 {s : ℕ} (hs : 1847 ≤ s) :
    epeakE s 679 < (1 + (8 / 3) * (2 / 3) ^ 679) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m679

theorem dc_neg_of_ge_m679 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 679)) / 16 + G / (64 * 3 ^ 679))
        + epeakE s 679)
    (hs : 1847 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m679


end CollatzConjecture.EPeakDcThresholdsExt84
