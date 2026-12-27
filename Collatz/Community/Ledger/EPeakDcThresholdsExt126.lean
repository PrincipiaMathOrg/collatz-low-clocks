import Collatz.Community.Ledger.EPeakDcThresholdsExt120

-- [lean-e] dc sign thresholds m=1008..1015 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt120; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt126

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1008 : epeakE 2738 1008 < (1 + (8 / 3) * (2 / 3) ^ 1008) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2738) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2738) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2738 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1007) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1008) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1009) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1008) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1008 {s : ℕ} (hs : 2738 ≤ s) :
    epeakE s 1008 < (1 + (8 / 3) * (2 / 3) ^ 1008) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1008

theorem dc_neg_of_ge_m1008 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1008)) / 16 + G / (64 * 3 ^ 1008))
        + epeakE s 1008)
    (hs : 2738 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1008


theorem threshold_m1009 : epeakE 2741 1009 < (1 + (8 / 3) * (2 / 3) ^ 1009) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2741) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2741) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2741 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1008) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1009) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1010) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1009) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1009 {s : ℕ} (hs : 2741 ≤ s) :
    epeakE s 1009 < (1 + (8 / 3) * (2 / 3) ^ 1009) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1009

theorem dc_neg_of_ge_m1009 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1009)) / 16 + G / (64 * 3 ^ 1009))
        + epeakE s 1009)
    (hs : 2741 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1009


theorem threshold_m1010 : epeakE 2743 1010 < (1 + (8 / 3) * (2 / 3) ^ 1010) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2743) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2743) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2743 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1009) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1010) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1011) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1010) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1010 {s : ℕ} (hs : 2743 ≤ s) :
    epeakE s 1010 < (1 + (8 / 3) * (2 / 3) ^ 1010) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1010

theorem dc_neg_of_ge_m1010 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1010)) / 16 + G / (64 * 3 ^ 1010))
        + epeakE s 1010)
    (hs : 2743 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1010


theorem threshold_m1011 : epeakE 2746 1011 < (1 + (8 / 3) * (2 / 3) ^ 1011) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2746) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2746) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2746 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1010) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1011) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1012) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1011) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1011 {s : ℕ} (hs : 2746 ≤ s) :
    epeakE s 1011 < (1 + (8 / 3) * (2 / 3) ^ 1011) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1011

theorem dc_neg_of_ge_m1011 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1011)) / 16 + G / (64 * 3 ^ 1011))
        + epeakE s 1011)
    (hs : 2746 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1011


theorem threshold_m1012 : epeakE 2749 1012 < (1 + (8 / 3) * (2 / 3) ^ 1012) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2749) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2749) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2749 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1011) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1012) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1013) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1012) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1012 {s : ℕ} (hs : 2749 ≤ s) :
    epeakE s 1012 < (1 + (8 / 3) * (2 / 3) ^ 1012) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1012

theorem dc_neg_of_ge_m1012 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1012)) / 16 + G / (64 * 3 ^ 1012))
        + epeakE s 1012)
    (hs : 2749 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1012


theorem threshold_m1013 : epeakE 2752 1013 < (1 + (8 / 3) * (2 / 3) ^ 1013) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2752) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2752) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2752 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1012) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1013) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1014) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1013) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1013 {s : ℕ} (hs : 2752 ≤ s) :
    epeakE s 1013 < (1 + (8 / 3) * (2 / 3) ^ 1013) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1013

theorem dc_neg_of_ge_m1013 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1013)) / 16 + G / (64 * 3 ^ 1013))
        + epeakE s 1013)
    (hs : 2752 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1013


theorem threshold_m1014 : epeakE 2754 1014 < (1 + (8 / 3) * (2 / 3) ^ 1014) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2754) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2754) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2754 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1013) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1014) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1015) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1014) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1014 {s : ℕ} (hs : 2754 ≤ s) :
    epeakE s 1014 < (1 + (8 / 3) * (2 / 3) ^ 1014) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1014

theorem dc_neg_of_ge_m1014 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1014)) / 16 + G / (64 * 3 ^ 1014))
        + epeakE s 1014)
    (hs : 2754 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1014


theorem threshold_m1015 : epeakE 2757 1015 < (1 + (8 / 3) * (2 / 3) ^ 1015) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2757) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2757) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2757 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1014) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1015) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1016) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1015) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1015 {s : ℕ} (hs : 2757 ≤ s) :
    epeakE s 1015 < (1 + (8 / 3) * (2 / 3) ^ 1015) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1015

theorem dc_neg_of_ge_m1015 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1015)) / 16 + G / (64 * 3 ^ 1015))
        + epeakE s 1015)
    (hs : 2757 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1015


end CollatzConjecture.EPeakDcThresholdsExt126
