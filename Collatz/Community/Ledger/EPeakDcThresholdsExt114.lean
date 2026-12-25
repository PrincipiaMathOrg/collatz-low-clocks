import Collatz.Community.Ledger.EPeakDcThresholdsExt113

/- [lean-e] dc sign thresholds m=912..919 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt114

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m912 : epeakE 2478 912 < (1 + (8 / 3) * (2 / 3) ^ 912) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2478) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2478) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2478 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 911) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 912) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 913) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 912) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m912 {s : ℕ} (hs : 2478 ≤ s) :
    epeakE s 912 < (1 + (8 / 3) * (2 / 3) ^ 912) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m912

theorem dc_neg_of_ge_m912 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 912)) / 16 + G / (64 * 3 ^ 912))
        + epeakE s 912)
    (hs : 2478 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m912

theorem threshold_m913 : epeakE 2481 913 < (1 + (8 / 3) * (2 / 3) ^ 913) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2481) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2481) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2481 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 912) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 913) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 914) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 913) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m913 {s : ℕ} (hs : 2481 ≤ s) :
    epeakE s 913 < (1 + (8 / 3) * (2 / 3) ^ 913) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m913

theorem dc_neg_of_ge_m913 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 913)) / 16 + G / (64 * 3 ^ 913))
        + epeakE s 913)
    (hs : 2481 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m913

theorem threshold_m914 : epeakE 2483 914 < (1 + (8 / 3) * (2 / 3) ^ 914) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2483) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2483) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2483 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 913) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 914) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 915) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 914) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m914 {s : ℕ} (hs : 2483 ≤ s) :
    epeakE s 914 < (1 + (8 / 3) * (2 / 3) ^ 914) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m914

theorem dc_neg_of_ge_m914 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 914)) / 16 + G / (64 * 3 ^ 914))
        + epeakE s 914)
    (hs : 2483 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m914

theorem threshold_m915 : epeakE 2486 915 < (1 + (8 / 3) * (2 / 3) ^ 915) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2486) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2486) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2486 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 914) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 915) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 916) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 915) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m915 {s : ℕ} (hs : 2486 ≤ s) :
    epeakE s 915 < (1 + (8 / 3) * (2 / 3) ^ 915) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m915

theorem dc_neg_of_ge_m915 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 915)) / 16 + G / (64 * 3 ^ 915))
        + epeakE s 915)
    (hs : 2486 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m915

theorem threshold_m916 : epeakE 2489 916 < (1 + (8 / 3) * (2 / 3) ^ 916) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2489) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2489) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2489 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 915) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 916) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 917) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 916) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m916 {s : ℕ} (hs : 2489 ≤ s) :
    epeakE s 916 < (1 + (8 / 3) * (2 / 3) ^ 916) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m916

theorem dc_neg_of_ge_m916 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 916)) / 16 + G / (64 * 3 ^ 916))
        + epeakE s 916)
    (hs : 2489 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m916

theorem threshold_m917 : epeakE 2492 917 < (1 + (8 / 3) * (2 / 3) ^ 917) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2492) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2492) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2492 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 916) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 917) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 918) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 917) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m917 {s : ℕ} (hs : 2492 ≤ s) :
    epeakE s 917 < (1 + (8 / 3) * (2 / 3) ^ 917) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m917

theorem dc_neg_of_ge_m917 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 917)) / 16 + G / (64 * 3 ^ 917))
        + epeakE s 917)
    (hs : 2492 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m917

theorem threshold_m918 : epeakE 2494 918 < (1 + (8 / 3) * (2 / 3) ^ 918) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2494) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2494) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2494 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 917) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 918) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 919) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 918) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m918 {s : ℕ} (hs : 2494 ≤ s) :
    epeakE s 918 < (1 + (8 / 3) * (2 / 3) ^ 918) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m918

theorem dc_neg_of_ge_m918 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 918)) / 16 + G / (64 * 3 ^ 918))
        + epeakE s 918)
    (hs : 2494 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m918

theorem threshold_m919 : epeakE 2497 919 < (1 + (8 / 3) * (2 / 3) ^ 919) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2497) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2497) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2497 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 918) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 919) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 920) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 919) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m919 {s : ℕ} (hs : 2497 ≤ s) :
    epeakE s 919 < (1 + (8 / 3) * (2 / 3) ^ 919) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m919

theorem dc_neg_of_ge_m919 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 919)) / 16 + G / (64 * 3 ^ 919))
        + epeakE s 919)
    (hs : 2497 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m919

end CollatzConjecture.EPeakDcThresholdsExt114
