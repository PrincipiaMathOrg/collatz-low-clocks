import Collatz.Community.Ledger.EPeakDcThresholdsExt259

-- [lean-e] dc sign thresholds m=2128..2135 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt259; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt266

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2128 : epeakE 5773 2128 < (1 + (8 / 3) * (2 / 3) ^ 2128) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5773) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5773) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5773 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2127) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2128) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2129) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2128) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2128 {s : ℕ} (hs : 5773 ≤ s) :
    epeakE s 2128 < (1 + (8 / 3) * (2 / 3) ^ 2128) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2128

theorem dc_neg_of_ge_m2128 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2128)) / 16 + G / (64 * 3 ^ 2128))
        + epeakE s 2128)
    (hs : 5773 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2128


theorem threshold_m2129 : epeakE 5775 2129 < (1 + (8 / 3) * (2 / 3) ^ 2129) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5775) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5775) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5775 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2128) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2129) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2130) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2129) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2129 {s : ℕ} (hs : 5775 ≤ s) :
    epeakE s 2129 < (1 + (8 / 3) * (2 / 3) ^ 2129) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2129

theorem dc_neg_of_ge_m2129 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2129)) / 16 + G / (64 * 3 ^ 2129))
        + epeakE s 2129)
    (hs : 5775 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2129


theorem threshold_m2130 : epeakE 5778 2130 < (1 + (8 / 3) * (2 / 3) ^ 2130) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5778) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5778) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5778 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2129) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2130) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2131) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2130) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2130 {s : ℕ} (hs : 5778 ≤ s) :
    epeakE s 2130 < (1 + (8 / 3) * (2 / 3) ^ 2130) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2130

theorem dc_neg_of_ge_m2130 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2130)) / 16 + G / (64 * 3 ^ 2130))
        + epeakE s 2130)
    (hs : 5778 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2130


theorem threshold_m2131 : epeakE 5781 2131 < (1 + (8 / 3) * (2 / 3) ^ 2131) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5781) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5781) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5781 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2130) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2131) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2132) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2131) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2131 {s : ℕ} (hs : 5781 ≤ s) :
    epeakE s 2131 < (1 + (8 / 3) * (2 / 3) ^ 2131) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2131

theorem dc_neg_of_ge_m2131 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2131)) / 16 + G / (64 * 3 ^ 2131))
        + epeakE s 2131)
    (hs : 5781 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2131


theorem threshold_m2132 : epeakE 5784 2132 < (1 + (8 / 3) * (2 / 3) ^ 2132) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5784) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5784) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5784 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2131) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2132) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2133) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2132) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2132 {s : ℕ} (hs : 5784 ≤ s) :
    epeakE s 2132 < (1 + (8 / 3) * (2 / 3) ^ 2132) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2132

theorem dc_neg_of_ge_m2132 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2132)) / 16 + G / (64 * 3 ^ 2132))
        + epeakE s 2132)
    (hs : 5784 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2132


theorem threshold_m2133 : epeakE 5786 2133 < (1 + (8 / 3) * (2 / 3) ^ 2133) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5786) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5786) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5786 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2132) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2133) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2134) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2133) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2133 {s : ℕ} (hs : 5786 ≤ s) :
    epeakE s 2133 < (1 + (8 / 3) * (2 / 3) ^ 2133) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2133

theorem dc_neg_of_ge_m2133 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2133)) / 16 + G / (64 * 3 ^ 2133))
        + epeakE s 2133)
    (hs : 5786 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2133


theorem threshold_m2134 : epeakE 5789 2134 < (1 + (8 / 3) * (2 / 3) ^ 2134) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5789) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5789) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5789 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2133) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2134) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2135) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2134) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2134 {s : ℕ} (hs : 5789 ≤ s) :
    epeakE s 2134 < (1 + (8 / 3) * (2 / 3) ^ 2134) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2134

theorem dc_neg_of_ge_m2134 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2134)) / 16 + G / (64 * 3 ^ 2134))
        + epeakE s 2134)
    (hs : 5789 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2134


theorem threshold_m2135 : epeakE 5792 2135 < (1 + (8 / 3) * (2 / 3) ^ 2135) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5792) = (((108 / 125 : ℝ)) ^ 128) ^ 45 * ((108 / 125 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5792) = (((2 / 3 : ℝ)) ^ 128) ^ 45 * ((2 / 3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5792 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2134) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2135) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2136) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2135) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2135 {s : ℕ} (hs : 5792 ≤ s) :
    epeakE s 2135 < (1 + (8 / 3) * (2 / 3) ^ 2135) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2135

theorem dc_neg_of_ge_m2135 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2135)) / 16 + G / (64 * 3 ^ 2135))
        + epeakE s 2135)
    (hs : 5792 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2135


end CollatzConjecture.EPeakDcThresholdsExt266
