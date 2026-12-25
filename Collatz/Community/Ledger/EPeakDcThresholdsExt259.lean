import Collatz.Community.Ledger.EPeakDcThresholdsExt247

-- [lean-e] dc sign thresholds m=2072..2079 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt247; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt259

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2072 : epeakE 5621 2072 < (1 + (8 / 3) * (2 / 3) ^ 2072) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5621) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5621) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5621 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2071) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2072) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2073) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2072) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2072 {s : ℕ} (hs : 5621 ≤ s) :
    epeakE s 2072 < (1 + (8 / 3) * (2 / 3) ^ 2072) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2072

theorem dc_neg_of_ge_m2072 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2072)) / 16 + G / (64 * 3 ^ 2072))
        + epeakE s 2072)
    (hs : 5621 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2072


theorem threshold_m2073 : epeakE 5624 2073 < (1 + (8 / 3) * (2 / 3) ^ 2073) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5624) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5624) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5624 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2072) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2073) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2074) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2073) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2073 {s : ℕ} (hs : 5624 ≤ s) :
    epeakE s 2073 < (1 + (8 / 3) * (2 / 3) ^ 2073) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2073

theorem dc_neg_of_ge_m2073 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2073)) / 16 + G / (64 * 3 ^ 2073))
        + epeakE s 2073)
    (hs : 5624 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2073


theorem threshold_m2074 : epeakE 5626 2074 < (1 + (8 / 3) * (2 / 3) ^ 2074) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5626) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5626) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5626 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2073) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2074) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2075) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2074) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2074 {s : ℕ} (hs : 5626 ≤ s) :
    epeakE s 2074 < (1 + (8 / 3) * (2 / 3) ^ 2074) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2074

theorem dc_neg_of_ge_m2074 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2074)) / 16 + G / (64 * 3 ^ 2074))
        + epeakE s 2074)
    (hs : 5626 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2074


theorem threshold_m2075 : epeakE 5629 2075 < (1 + (8 / 3) * (2 / 3) ^ 2075) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5629) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5629) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5629 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2074) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2075) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2076) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2075) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2075 {s : ℕ} (hs : 5629 ≤ s) :
    epeakE s 2075 < (1 + (8 / 3) * (2 / 3) ^ 2075) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2075

theorem dc_neg_of_ge_m2075 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2075)) / 16 + G / (64 * 3 ^ 2075))
        + epeakE s 2075)
    (hs : 5629 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2075


theorem threshold_m2076 : epeakE 5632 2076 < (1 + (8 / 3) * (2 / 3) ^ 2076) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5632) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5632) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5632 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2075) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2076) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2077) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2076) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2076 {s : ℕ} (hs : 5632 ≤ s) :
    epeakE s 2076 < (1 + (8 / 3) * (2 / 3) ^ 2076) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2076

theorem dc_neg_of_ge_m2076 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2076)) / 16 + G / (64 * 3 ^ 2076))
        + epeakE s 2076)
    (hs : 5632 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2076


theorem threshold_m2077 : epeakE 5635 2077 < (1 + (8 / 3) * (2 / 3) ^ 2077) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5635) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5635) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5635 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2076) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2077) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2078) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2077) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2077 {s : ℕ} (hs : 5635 ≤ s) :
    epeakE s 2077 < (1 + (8 / 3) * (2 / 3) ^ 2077) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2077

theorem dc_neg_of_ge_m2077 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2077)) / 16 + G / (64 * 3 ^ 2077))
        + epeakE s 2077)
    (hs : 5635 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2077


theorem threshold_m2078 : epeakE 5637 2078 < (1 + (8 / 3) * (2 / 3) ^ 2078) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5637) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5637) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5637 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2077) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2078) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2079) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2078) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2078 {s : ℕ} (hs : 5637 ≤ s) :
    epeakE s 2078 < (1 + (8 / 3) * (2 / 3) ^ 2078) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2078

theorem dc_neg_of_ge_m2078 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2078)) / 16 + G / (64 * 3 ^ 2078))
        + epeakE s 2078)
    (hs : 5637 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2078


theorem threshold_m2079 : epeakE 5640 2079 < (1 + (8 / 3) * (2 / 3) ^ 2079) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5640) = (((108 / 125 : ℝ)) ^ 128) ^ 44 * ((108 / 125 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5640) = (((2 / 3 : ℝ)) ^ 128) ^ 44 * ((2 / 3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5640 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2078) = (((2 : ℝ)) ^ 128) ^ 16 * ((2 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2079) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2080) = (((3 : ℝ)) ^ 128) ^ 16 * ((3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2079) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2079 {s : ℕ} (hs : 5640 ≤ s) :
    epeakE s 2079 < (1 + (8 / 3) * (2 / 3) ^ 2079) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2079

theorem dc_neg_of_ge_m2079 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2079)) / 16 + G / (64 * 3 ^ 2079))
        + epeakE s 2079)
    (hs : 5640 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2079


end CollatzConjecture.EPeakDcThresholdsExt259
