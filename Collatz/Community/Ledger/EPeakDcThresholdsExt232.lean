import Collatz.Community.Ledger.EPeakDcThresholdsExt225

-- dc thresholds, importing landed Ext225. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt232

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1856 : epeakE 5036 1856 < (1 + (8 / 3) * (2 / 3) ^ 1856) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5036) = ((((108 / 125 : ℝ))) ^ 128) ^ 39 * (((108 / 125 : ℝ))) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5036) = ((((2 / 3 : ℝ))) ^ 128) ^ 39 * (((2 / 3 : ℝ))) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5036 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1855) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1856) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1857) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1856) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1856 {s : ℕ} (hs : 5036 ≤ s) :
    epeakE s 1856 < (1 + (8 / 3) * (2 / 3) ^ 1856) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1856
theorem dc_neg_of_ge_m1856 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1856)) / 16 + G / (64 * 3 ^ 1856)) + epeakE s 1856)
    (hs : 5036 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1856


theorem threshold_m1857 : epeakE 5038 1857 < (1 + (8 / 3) * (2 / 3) ^ 1857) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5038) = ((((108 / 125 : ℝ))) ^ 128) ^ 39 * (((108 / 125 : ℝ))) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5038) = ((((2 / 3 : ℝ))) ^ 128) ^ 39 * (((2 / 3 : ℝ))) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5038 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1856) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1857) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1858) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1857) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1857 {s : ℕ} (hs : 5038 ≤ s) :
    epeakE s 1857 < (1 + (8 / 3) * (2 / 3) ^ 1857) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1857
theorem dc_neg_of_ge_m1857 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1857)) / 16 + G / (64 * 3 ^ 1857)) + epeakE s 1857)
    (hs : 5038 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1857


theorem threshold_m1858 : epeakE 5041 1858 < (1 + (8 / 3) * (2 / 3) ^ 1858) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5041) = ((((108 / 125 : ℝ))) ^ 128) ^ 39 * (((108 / 125 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5041) = ((((2 / 3 : ℝ))) ^ 128) ^ 39 * (((2 / 3 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5041 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1857) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1858) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1859) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1858) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1858 {s : ℕ} (hs : 5041 ≤ s) :
    epeakE s 1858 < (1 + (8 / 3) * (2 / 3) ^ 1858) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1858
theorem dc_neg_of_ge_m1858 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1858)) / 16 + G / (64 * 3 ^ 1858)) + epeakE s 1858)
    (hs : 5041 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1858


theorem threshold_m1859 : epeakE 5044 1859 < (1 + (8 / 3) * (2 / 3) ^ 1859) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5044) = ((((108 / 125 : ℝ))) ^ 128) ^ 39 * (((108 / 125 : ℝ))) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5044) = ((((2 / 3 : ℝ))) ^ 128) ^ 39 * (((2 / 3 : ℝ))) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5044 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1858) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1859) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1860) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1859) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1859 {s : ℕ} (hs : 5044 ≤ s) :
    epeakE s 1859 < (1 + (8 / 3) * (2 / 3) ^ 1859) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1859
theorem dc_neg_of_ge_m1859 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1859)) / 16 + G / (64 * 3 ^ 1859)) + epeakE s 1859)
    (hs : 5044 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1859


theorem threshold_m1860 : epeakE 5047 1860 < (1 + (8 / 3) * (2 / 3) ^ 1860) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5047) = ((((108 / 125 : ℝ))) ^ 128) ^ 39 * (((108 / 125 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5047) = ((((2 / 3 : ℝ))) ^ 128) ^ 39 * (((2 / 3 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5047 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1859) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1860) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1861) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1860) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1860 {s : ℕ} (hs : 5047 ≤ s) :
    epeakE s 1860 < (1 + (8 / 3) * (2 / 3) ^ 1860) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1860
theorem dc_neg_of_ge_m1860 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1860)) / 16 + G / (64 * 3 ^ 1860)) + epeakE s 1860)
    (hs : 5047 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1860


theorem threshold_m1861 : epeakE 5049 1861 < (1 + (8 / 3) * (2 / 3) ^ 1861) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5049) = ((((108 / 125 : ℝ))) ^ 128) ^ 39 * (((108 / 125 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5049) = ((((2 / 3 : ℝ))) ^ 128) ^ 39 * (((2 / 3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5049 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1860) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1861) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1862) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1861) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1861 {s : ℕ} (hs : 5049 ≤ s) :
    epeakE s 1861 < (1 + (8 / 3) * (2 / 3) ^ 1861) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1861
theorem dc_neg_of_ge_m1861 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1861)) / 16 + G / (64 * 3 ^ 1861)) + epeakE s 1861)
    (hs : 5049 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1861


theorem threshold_m1862 : epeakE 5052 1862 < (1 + (8 / 3) * (2 / 3) ^ 1862) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5052) = ((((108 / 125 : ℝ))) ^ 128) ^ 39 * (((108 / 125 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5052) = ((((2 / 3 : ℝ))) ^ 128) ^ 39 * (((2 / 3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5052 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1861) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1862) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1863) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1862) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1862 {s : ℕ} (hs : 5052 ≤ s) :
    epeakE s 1862 < (1 + (8 / 3) * (2 / 3) ^ 1862) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1862
theorem dc_neg_of_ge_m1862 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1862)) / 16 + G / (64 * 3 ^ 1862)) + epeakE s 1862)
    (hs : 5052 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1862


theorem threshold_m1863 : epeakE 5055 1863 < (1 + (8 / 3) * (2 / 3) ^ 1863) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5055) = ((((108 / 125 : ℝ))) ^ 128) ^ 39 * (((108 / 125 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5055) = ((((2 / 3 : ℝ))) ^ 128) ^ 39 * (((2 / 3 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5055 + 2)) = ((2 : ℝ) ^ 128) ^ 39 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1862) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1863) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1864) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1863) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1863 {s : ℕ} (hs : 5055 ≤ s) :
    epeakE s 1863 < (1 + (8 / 3) * (2 / 3) ^ 1863) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1863
theorem dc_neg_of_ge_m1863 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1863)) / 16 + G / (64 * 3 ^ 1863)) + epeakE s 1863)
    (hs : 5055 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1863


end CollatzConjecture.EPeakDcThresholdsExt232
