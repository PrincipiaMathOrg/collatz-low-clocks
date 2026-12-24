import Collatz.Community.Ledger.EPeakDcThresholdsExt124

/- [lean-e] dc sign thresholds m=1040..1047 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt124; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt130

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1040 : epeakE 2825 1040 < (1 + (8 / 3) * (2 / 3) ^ 1040) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2825) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2825) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2825 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1039) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1040) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1041) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1040) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1040 {s : ℕ} (hs : 2825 ≤ s) :
    epeakE s 1040 < (1 + (8 / 3) * (2 / 3) ^ 1040) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1040

theorem dc_neg_of_ge_m1040 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1040)) / 16 + G / (64 * 3 ^ 1040))
        + epeakE s 1040)
    (hs : 2825 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1040

theorem threshold_m1041 : epeakE 2827 1041 < (1 + (8 / 3) * (2 / 3) ^ 1041) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2827) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2827) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2827 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1040) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1041) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1042) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1041) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1041 {s : ℕ} (hs : 2827 ≤ s) :
    epeakE s 1041 < (1 + (8 / 3) * (2 / 3) ^ 1041) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1041

theorem dc_neg_of_ge_m1041 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1041)) / 16 + G / (64 * 3 ^ 1041))
        + epeakE s 1041)
    (hs : 2827 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1041

theorem threshold_m1042 : epeakE 2830 1042 < (1 + (8 / 3) * (2 / 3) ^ 1042) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2830) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2830) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2830 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1041) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1042) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1043) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1042) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1042 {s : ℕ} (hs : 2830 ≤ s) :
    epeakE s 1042 < (1 + (8 / 3) * (2 / 3) ^ 1042) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1042

theorem dc_neg_of_ge_m1042 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1042)) / 16 + G / (64 * 3 ^ 1042))
        + epeakE s 1042)
    (hs : 2830 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1042

theorem threshold_m1043 : epeakE 2833 1043 < (1 + (8 / 3) * (2 / 3) ^ 1043) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2833) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2833) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2833 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1042) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1043) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1044) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1043) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1043 {s : ℕ} (hs : 2833 ≤ s) :
    epeakE s 1043 < (1 + (8 / 3) * (2 / 3) ^ 1043) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1043

theorem dc_neg_of_ge_m1043 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1043)) / 16 + G / (64 * 3 ^ 1043))
        + epeakE s 1043)
    (hs : 2833 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1043

theorem threshold_m1044 : epeakE 2836 1044 < (1 + (8 / 3) * (2 / 3) ^ 1044) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2836) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2836) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2836 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1043) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1044) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1045) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1044) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1044 {s : ℕ} (hs : 2836 ≤ s) :
    epeakE s 1044 < (1 + (8 / 3) * (2 / 3) ^ 1044) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1044

theorem dc_neg_of_ge_m1044 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1044)) / 16 + G / (64 * 3 ^ 1044))
        + epeakE s 1044)
    (hs : 2836 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1044

theorem threshold_m1045 : epeakE 2838 1045 < (1 + (8 / 3) * (2 / 3) ^ 1045) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2838) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2838) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2838 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1044) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1045) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1046) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1045) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1045 {s : ℕ} (hs : 2838 ≤ s) :
    epeakE s 1045 < (1 + (8 / 3) * (2 / 3) ^ 1045) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1045

theorem dc_neg_of_ge_m1045 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1045)) / 16 + G / (64 * 3 ^ 1045))
        + epeakE s 1045)
    (hs : 2838 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1045

theorem threshold_m1046 : epeakE 2841 1046 < (1 + (8 / 3) * (2 / 3) ^ 1046) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2841) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2841) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2841 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1045) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1046) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1047) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1046) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1046 {s : ℕ} (hs : 2841 ≤ s) :
    epeakE s 1046 < (1 + (8 / 3) * (2 / 3) ^ 1046) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1046

theorem dc_neg_of_ge_m1046 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1046)) / 16 + G / (64 * 3 ^ 1046))
        + epeakE s 1046)
    (hs : 2841 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1046

theorem threshold_m1047 : epeakE 2844 1047 < (1 + (8 / 3) * (2 / 3) ^ 1047) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2844) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2844) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2844 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1046) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1047) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1048) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1047) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1047 {s : ℕ} (hs : 2844 ≤ s) :
    epeakE s 1047 < (1 + (8 / 3) * (2 / 3) ^ 1047) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1047

theorem dc_neg_of_ge_m1047 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1047)) / 16 + G / (64 * 3 ^ 1047))
        + epeakE s 1047)
    (hs : 2844 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1047

end CollatzConjecture.EPeakDcThresholdsExt130
