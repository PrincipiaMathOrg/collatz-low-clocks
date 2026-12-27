import Collatz.Community.Ledger.EPeakDcThresholdsExt212

-- dc thresholds, importing landed Ext212. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt225

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1800 : epeakE 4884 1800 < (1 + (8 / 3) * (2 / 3) ^ 1800) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4884) = ((((108 / 125 : ℝ))) ^ 128) ^ 38 * (((108 / 125 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4884) = ((((2 / 3 : ℝ))) ^ 128) ^ 38 * (((2 / 3 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4884 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1799) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1800) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1801) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1800) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1800 {s : ℕ} (hs : 4884 ≤ s) :
    epeakE s 1800 < (1 + (8 / 3) * (2 / 3) ^ 1800) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1800
theorem dc_neg_of_ge_m1800 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1800)) / 16 + G / (64 * 3 ^ 1800)) + epeakE s 1800)
    (hs : 4884 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1800


theorem threshold_m1801 : epeakE 4887 1801 < (1 + (8 / 3) * (2 / 3) ^ 1801) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4887) = ((((108 / 125 : ℝ))) ^ 128) ^ 38 * (((108 / 125 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4887) = ((((2 / 3 : ℝ))) ^ 128) ^ 38 * (((2 / 3 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4887 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1800) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1801) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1802) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1801) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1801 {s : ℕ} (hs : 4887 ≤ s) :
    epeakE s 1801 < (1 + (8 / 3) * (2 / 3) ^ 1801) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1801
theorem dc_neg_of_ge_m1801 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1801)) / 16 + G / (64 * 3 ^ 1801)) + epeakE s 1801)
    (hs : 4887 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1801


theorem threshold_m1802 : epeakE 4889 1802 < (1 + (8 / 3) * (2 / 3) ^ 1802) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4889) = ((((108 / 125 : ℝ))) ^ 128) ^ 38 * (((108 / 125 : ℝ))) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4889) = ((((2 / 3 : ℝ))) ^ 128) ^ 38 * (((2 / 3 : ℝ))) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4889 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1801) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1802) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1803) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1802) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1802 {s : ℕ} (hs : 4889 ≤ s) :
    epeakE s 1802 < (1 + (8 / 3) * (2 / 3) ^ 1802) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1802
theorem dc_neg_of_ge_m1802 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1802)) / 16 + G / (64 * 3 ^ 1802)) + epeakE s 1802)
    (hs : 4889 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1802


theorem threshold_m1803 : epeakE 4892 1803 < (1 + (8 / 3) * (2 / 3) ^ 1803) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4892) = ((((108 / 125 : ℝ))) ^ 128) ^ 38 * (((108 / 125 : ℝ))) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4892) = ((((2 / 3 : ℝ))) ^ 128) ^ 38 * (((2 / 3 : ℝ))) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4892 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1802) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1803) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1804) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1803) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1803 {s : ℕ} (hs : 4892 ≤ s) :
    epeakE s 1803 < (1 + (8 / 3) * (2 / 3) ^ 1803) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1803
theorem dc_neg_of_ge_m1803 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1803)) / 16 + G / (64 * 3 ^ 1803)) + epeakE s 1803)
    (hs : 4892 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1803


theorem threshold_m1804 : epeakE 4895 1804 < (1 + (8 / 3) * (2 / 3) ^ 1804) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4895) = ((((108 / 125 : ℝ))) ^ 128) ^ 38 * (((108 / 125 : ℝ))) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4895) = ((((2 / 3 : ℝ))) ^ 128) ^ 38 * (((2 / 3 : ℝ))) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4895 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1803) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1804) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1805) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1804) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1804 {s : ℕ} (hs : 4895 ≤ s) :
    epeakE s 1804 < (1 + (8 / 3) * (2 / 3) ^ 1804) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1804
theorem dc_neg_of_ge_m1804 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1804)) / 16 + G / (64 * 3 ^ 1804)) + epeakE s 1804)
    (hs : 4895 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1804


theorem threshold_m1805 : epeakE 4898 1805 < (1 + (8 / 3) * (2 / 3) ^ 1805) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4898) = ((((108 / 125 : ℝ))) ^ 128) ^ 38 * (((108 / 125 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4898) = ((((2 / 3 : ℝ))) ^ 128) ^ 38 * (((2 / 3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4898 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1804) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1805) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1806) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1805) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1805 {s : ℕ} (hs : 4898 ≤ s) :
    epeakE s 1805 < (1 + (8 / 3) * (2 / 3) ^ 1805) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1805
theorem dc_neg_of_ge_m1805 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1805)) / 16 + G / (64 * 3 ^ 1805)) + epeakE s 1805)
    (hs : 4898 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1805


theorem threshold_m1806 : epeakE 4900 1806 < (1 + (8 / 3) * (2 / 3) ^ 1806) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4900) = ((((108 / 125 : ℝ))) ^ 128) ^ 38 * (((108 / 125 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4900) = ((((2 / 3 : ℝ))) ^ 128) ^ 38 * (((2 / 3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4900 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1805) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1806) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1807) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1806) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1806 {s : ℕ} (hs : 4900 ≤ s) :
    epeakE s 1806 < (1 + (8 / 3) * (2 / 3) ^ 1806) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1806
theorem dc_neg_of_ge_m1806 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1806)) / 16 + G / (64 * 3 ^ 1806)) + epeakE s 1806)
    (hs : 4900 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1806


theorem threshold_m1807 : epeakE 4903 1807 < (1 + (8 / 3) * (2 / 3) ^ 1807) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4903) = ((((108 / 125 : ℝ))) ^ 128) ^ 38 * (((108 / 125 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4903) = ((((2 / 3 : ℝ))) ^ 128) ^ 38 * (((2 / 3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4903 + 2)) = ((2 : ℝ) ^ 128) ^ 38 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1806) = ((((2 : ℝ))) ^ 128) ^ 14 * (((2 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1807) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1808) = ((((3 : ℝ))) ^ 128) ^ 14 * (((3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1807) = ((((2 / 3 : ℝ))) ^ 128) ^ 14 * (((2 / 3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1807 {s : ℕ} (hs : 4903 ≤ s) :
    epeakE s 1807 < (1 + (8 / 3) * (2 / 3) ^ 1807) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1807
theorem dc_neg_of_ge_m1807 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1807)) / 16 + G / (64 * 3 ^ 1807)) + epeakE s 1807)
    (hs : 4903 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1807


end CollatzConjecture.EPeakDcThresholdsExt225
