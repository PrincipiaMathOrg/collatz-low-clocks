import Collatz.Community.Ledger.EPeakDcThresholdsExt222

-- [lean-e] dc sign thresholds m=1888..1895 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt222; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt236

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1888 : epeakE 5122 1888 < (1 + (8 / 3) * (2 / 3) ^ 1888) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5122) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5122) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5122 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1887) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1888) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1889) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1888) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1888 {s : ℕ} (hs : 5122 ≤ s) :
    epeakE s 1888 < (1 + (8 / 3) * (2 / 3) ^ 1888) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1888

theorem dc_neg_of_ge_m1888 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1888)) / 16 + G / (64 * 3 ^ 1888))
        + epeakE s 1888)
    (hs : 5122 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1888


theorem threshold_m1889 : epeakE 5125 1889 < (1 + (8 / 3) * (2 / 3) ^ 1889) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5125) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5125) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5125 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1888) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1889) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1890) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1889) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1889 {s : ℕ} (hs : 5125 ≤ s) :
    epeakE s 1889 < (1 + (8 / 3) * (2 / 3) ^ 1889) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1889

theorem dc_neg_of_ge_m1889 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1889)) / 16 + G / (64 * 3 ^ 1889))
        + epeakE s 1889)
    (hs : 5125 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1889


theorem threshold_m1890 : epeakE 5128 1890 < (1 + (8 / 3) * (2 / 3) ^ 1890) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5128) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5128) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5128 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1889) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1890) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1891) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1890) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1890 {s : ℕ} (hs : 5128 ≤ s) :
    epeakE s 1890 < (1 + (8 / 3) * (2 / 3) ^ 1890) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1890

theorem dc_neg_of_ge_m1890 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1890)) / 16 + G / (64 * 3 ^ 1890))
        + epeakE s 1890)
    (hs : 5128 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1890


theorem threshold_m1891 : epeakE 5131 1891 < (1 + (8 / 3) * (2 / 3) ^ 1891) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5131) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5131) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5131 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1890) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1891) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1892) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1891) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1891 {s : ℕ} (hs : 5131 ≤ s) :
    epeakE s 1891 < (1 + (8 / 3) * (2 / 3) ^ 1891) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1891

theorem dc_neg_of_ge_m1891 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1891)) / 16 + G / (64 * 3 ^ 1891))
        + epeakE s 1891)
    (hs : 5131 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1891


theorem threshold_m1892 : epeakE 5133 1892 < (1 + (8 / 3) * (2 / 3) ^ 1892) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5133) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5133) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5133 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1891) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1892) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1893) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1892) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1892 {s : ℕ} (hs : 5133 ≤ s) :
    epeakE s 1892 < (1 + (8 / 3) * (2 / 3) ^ 1892) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1892

theorem dc_neg_of_ge_m1892 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1892)) / 16 + G / (64 * 3 ^ 1892))
        + epeakE s 1892)
    (hs : 5133 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1892


theorem threshold_m1893 : epeakE 5136 1893 < (1 + (8 / 3) * (2 / 3) ^ 1893) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5136) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5136) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5136 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1892) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1893) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1894) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1893) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1893 {s : ℕ} (hs : 5136 ≤ s) :
    epeakE s 1893 < (1 + (8 / 3) * (2 / 3) ^ 1893) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1893

theorem dc_neg_of_ge_m1893 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1893)) / 16 + G / (64 * 3 ^ 1893))
        + epeakE s 1893)
    (hs : 5136 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1893


theorem threshold_m1894 : epeakE 5139 1894 < (1 + (8 / 3) * (2 / 3) ^ 1894) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5139) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5139) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5139 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1893) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1894) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1895) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1894) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1894 {s : ℕ} (hs : 5139 ≤ s) :
    epeakE s 1894 < (1 + (8 / 3) * (2 / 3) ^ 1894) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1894

theorem dc_neg_of_ge_m1894 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1894)) / 16 + G / (64 * 3 ^ 1894))
        + epeakE s 1894)
    (hs : 5139 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1894


theorem threshold_m1895 : epeakE 5141 1895 < (1 + (8 / 3) * (2 / 3) ^ 1895) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5141) = (((108 / 125 : ℝ)) ^ 128) ^ 40 * ((108 / 125 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5141) = (((2 / 3 : ℝ)) ^ 128) ^ 40 * ((2 / 3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5141 + 2)) = ((2 : ℝ) ^ 128) ^ 40 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1894) = (((2 : ℝ)) ^ 128) ^ 14 * ((2 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1895) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1896) = (((3 : ℝ)) ^ 128) ^ 14 * ((3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1895) = (((2 / 3 : ℝ)) ^ 128) ^ 14 * ((2 / 3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1895 {s : ℕ} (hs : 5141 ≤ s) :
    epeakE s 1895 < (1 + (8 / 3) * (2 / 3) ^ 1895) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1895

theorem dc_neg_of_ge_m1895 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1895)) / 16 + G / (64 * 3 ^ 1895))
        + epeakE s 1895)
    (hs : 5141 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1895


end CollatzConjecture.EPeakDcThresholdsExt236
