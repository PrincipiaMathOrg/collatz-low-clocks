import Collatz.Community.Ledger.EPeakDcThresholdsExt124

/- [lean-e] dc sign thresholds m=1032..1039 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext125-128 held by tcejvan19 unlanded at claim time, imports landed Ext124 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt129

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1032 : epeakE 2803 1032 < (1 + (8 / 3) * (2 / 3) ^ 1032) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2803) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2803) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2803 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1031) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1032) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1033) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1032) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1032 {s : ℕ} (hs : 2803 ≤ s) :
    epeakE s 1032 < (1 + (8 / 3) * (2 / 3) ^ 1032) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1032

theorem dc_neg_of_ge_m1032 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1032)) / 16 + G / (64 * 3 ^ 1032))
        + epeakE s 1032)
    (hs : 2803 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1032

theorem threshold_m1033 : epeakE 2806 1033 < (1 + (8 / 3) * (2 / 3) ^ 1033) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2806) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2806) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2806 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1032) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1033) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1034) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1033) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1033 {s : ℕ} (hs : 2806 ≤ s) :
    epeakE s 1033 < (1 + (8 / 3) * (2 / 3) ^ 1033) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1033

theorem dc_neg_of_ge_m1033 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1033)) / 16 + G / (64 * 3 ^ 1033))
        + epeakE s 1033)
    (hs : 2806 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1033

theorem threshold_m1034 : epeakE 2809 1034 < (1 + (8 / 3) * (2 / 3) ^ 1034) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2809) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2809) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2809 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1033) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1034) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1035) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1034) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1034 {s : ℕ} (hs : 2809 ≤ s) :
    epeakE s 1034 < (1 + (8 / 3) * (2 / 3) ^ 1034) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1034

theorem dc_neg_of_ge_m1034 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1034)) / 16 + G / (64 * 3 ^ 1034))
        + epeakE s 1034)
    (hs : 2809 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1034

theorem threshold_m1035 : epeakE 2811 1035 < (1 + (8 / 3) * (2 / 3) ^ 1035) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2811) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2811) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2811 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1034) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1035) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1036) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1035) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1035 {s : ℕ} (hs : 2811 ≤ s) :
    epeakE s 1035 < (1 + (8 / 3) * (2 / 3) ^ 1035) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1035

theorem dc_neg_of_ge_m1035 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1035)) / 16 + G / (64 * 3 ^ 1035))
        + epeakE s 1035)
    (hs : 2811 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1035

theorem threshold_m1036 : epeakE 2814 1036 < (1 + (8 / 3) * (2 / 3) ^ 1036) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2814) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2814) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2814 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1035) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1036) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1037) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1036) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1036 {s : ℕ} (hs : 2814 ≤ s) :
    epeakE s 1036 < (1 + (8 / 3) * (2 / 3) ^ 1036) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1036

theorem dc_neg_of_ge_m1036 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1036)) / 16 + G / (64 * 3 ^ 1036))
        + epeakE s 1036)
    (hs : 2814 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1036

theorem threshold_m1037 : epeakE 2817 1037 < (1 + (8 / 3) * (2 / 3) ^ 1037) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2817) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2817) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2817 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1036) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1037) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1038) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1037) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1037 {s : ℕ} (hs : 2817 ≤ s) :
    epeakE s 1037 < (1 + (8 / 3) * (2 / 3) ^ 1037) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1037

theorem dc_neg_of_ge_m1037 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1037)) / 16 + G / (64 * 3 ^ 1037))
        + epeakE s 1037)
    (hs : 2817 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1037

theorem threshold_m1038 : epeakE 2819 1038 < (1 + (8 / 3) * (2 / 3) ^ 1038) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2819) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2819) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2819 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1037) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1038) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1039) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1038) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1038 {s : ℕ} (hs : 2819 ≤ s) :
    epeakE s 1038 < (1 + (8 / 3) * (2 / 3) ^ 1038) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1038

theorem dc_neg_of_ge_m1038 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1038)) / 16 + G / (64 * 3 ^ 1038))
        + epeakE s 1038)
    (hs : 2819 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1038

theorem threshold_m1039 : epeakE 2822 1039 < (1 + (8 / 3) * (2 / 3) ^ 1039) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2822) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2822) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2822 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1038) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1039) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1040) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1039) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1039 {s : ℕ} (hs : 2822 ≤ s) :
    epeakE s 1039 < (1 + (8 / 3) * (2 / 3) ^ 1039) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1039

theorem dc_neg_of_ge_m1039 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1039)) / 16 + G / (64 * 3 ^ 1039))
        + epeakE s 1039)
    (hs : 2822 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1039

end CollatzConjecture.EPeakDcThresholdsExt129
