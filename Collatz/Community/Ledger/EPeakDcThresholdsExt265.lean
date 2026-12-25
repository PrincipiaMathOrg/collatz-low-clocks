import Collatz.Community.Ledger.EPeakDcThresholdsExt256

-- [lean-e] dc sign thresholds m=2120..2127 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt256; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt265

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2120 : epeakE 5751 2120 < (1 + (8 / 3) * (2 / 3) ^ 2120) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5751) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5751) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5751 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2119) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2120) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2121) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2120) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2120 {s : ℕ} (hs : 5751 ≤ s) :
    epeakE s 2120 < (1 + (8 / 3) * (2 / 3) ^ 2120) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2120

theorem dc_neg_of_ge_m2120 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2120)) / 16 + G / (64 * 3 ^ 2120))
        + epeakE s 2120)
    (hs : 5751 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2120


theorem threshold_m2121 : epeakE 5754 2121 < (1 + (8 / 3) * (2 / 3) ^ 2121) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5754) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5754) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5754 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2120) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2121) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2122) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2121) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2121 {s : ℕ} (hs : 5754 ≤ s) :
    epeakE s 2121 < (1 + (8 / 3) * (2 / 3) ^ 2121) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2121

theorem dc_neg_of_ge_m2121 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2121)) / 16 + G / (64 * 3 ^ 2121))
        + epeakE s 2121)
    (hs : 5754 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2121


theorem threshold_m2122 : epeakE 5756 2122 < (1 + (8 / 3) * (2 / 3) ^ 2122) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5756) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5756) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5756 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2121) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2122) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2123) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2122) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2122 {s : ℕ} (hs : 5756 ≤ s) :
    epeakE s 2122 < (1 + (8 / 3) * (2 / 3) ^ 2122) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2122

theorem dc_neg_of_ge_m2122 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2122)) / 16 + G / (64 * 3 ^ 2122))
        + epeakE s 2122)
    (hs : 5756 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2122


theorem threshold_m2123 : epeakE 5759 2123 < (1 + (8 / 3) * (2 / 3) ^ 2123) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5759) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5759) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5759 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2122) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2123) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2124) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2123) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2123 {s : ℕ} (hs : 5759 ≤ s) :
    epeakE s 2123 < (1 + (8 / 3) * (2 / 3) ^ 2123) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2123

theorem dc_neg_of_ge_m2123 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2123)) / 16 + G / (64 * 3 ^ 2123))
        + epeakE s 2123)
    (hs : 5759 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2123


theorem threshold_m2124 : epeakE 5762 2124 < (1 + (8 / 3) * (2 / 3) ^ 2124) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5762) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5762) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5762 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2123) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2124) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2125) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2124) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2124 {s : ℕ} (hs : 5762 ≤ s) :
    epeakE s 2124 < (1 + (8 / 3) * (2 / 3) ^ 2124) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2124

theorem dc_neg_of_ge_m2124 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2124)) / 16 + G / (64 * 3 ^ 2124))
        + epeakE s 2124)
    (hs : 5762 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2124


theorem threshold_m2125 : epeakE 5765 2125 < (1 + (8 / 3) * (2 / 3) ^ 2125) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5765) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5765) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5765 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2124) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2125) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2126) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2125) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2125 {s : ℕ} (hs : 5765 ≤ s) :
    epeakE s 2125 < (1 + (8 / 3) * (2 / 3) ^ 2125) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2125

theorem dc_neg_of_ge_m2125 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2125)) / 16 + G / (64 * 3 ^ 2125))
        + epeakE s 2125)
    (hs : 5765 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2125


theorem threshold_m2126 : epeakE 5767 2126 < (1 + (8 / 3) * (2 / 3) ^ 2126) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5767) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5767) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5767 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2125) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2126) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2127) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2126) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2126 {s : ℕ} (hs : 5767 ≤ s) :
    epeakE s 2126 < (1 + (8 / 3) * (2 / 3) ^ 2126) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2126

theorem dc_neg_of_ge_m2126 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2126)) / 16 + G / (64 * 3 ^ 2126))
        + epeakE s 2126)
    (hs : 5767 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2126


theorem threshold_m2127 : epeakE 5770 2127 < (1 + (8 / 3) * (2 / 3) ^ 2127) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5770) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5770) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5770 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2126) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2127) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2128) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2127) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2127 {s : ℕ} (hs : 5770 ≤ s) :
    epeakE s 2127 < (1 + (8 / 3) * (2 / 3) ^ 2127) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2127

theorem dc_neg_of_ge_m2127 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2127)) / 16 + G / (64 * 3 ^ 2127))
        + epeakE s 2127)
    (hs : 5770 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2127


end CollatzConjecture.EPeakDcThresholdsExt265
