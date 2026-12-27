import Collatz.Community.Ledger.EPeakDcThresholdsExt113

/- [lean-e] dc sign thresholds m=920..927 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext114 held by tcejvan19 unlanded at claim time, imports landed Ext113 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt115

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m920 : epeakE 2500 920 < (1 + (8 / 3) * (2 / 3) ^ 920) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2500) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2500) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2500 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 919) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 920) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 921) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 920) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m920 {s : ℕ} (hs : 2500 ≤ s) :
    epeakE s 920 < (1 + (8 / 3) * (2 / 3) ^ 920) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m920

theorem dc_neg_of_ge_m920 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 920)) / 16 + G / (64 * 3 ^ 920))
        + epeakE s 920)
    (hs : 2500 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m920

theorem threshold_m921 : epeakE 2502 921 < (1 + (8 / 3) * (2 / 3) ^ 921) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2502) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2502) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2502 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 920) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 921) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 922) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 921) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m921 {s : ℕ} (hs : 2502 ≤ s) :
    epeakE s 921 < (1 + (8 / 3) * (2 / 3) ^ 921) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m921

theorem dc_neg_of_ge_m921 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 921)) / 16 + G / (64 * 3 ^ 921))
        + epeakE s 921)
    (hs : 2502 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m921

theorem threshold_m922 : epeakE 2505 922 < (1 + (8 / 3) * (2 / 3) ^ 922) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2505) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2505) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2505 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 921) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 922) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 923) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 922) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m922 {s : ℕ} (hs : 2505 ≤ s) :
    epeakE s 922 < (1 + (8 / 3) * (2 / 3) ^ 922) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m922

theorem dc_neg_of_ge_m922 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 922)) / 16 + G / (64 * 3 ^ 922))
        + epeakE s 922)
    (hs : 2505 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m922

theorem threshold_m923 : epeakE 2508 923 < (1 + (8 / 3) * (2 / 3) ^ 923) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2508) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2508) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2508 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 922) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 923) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 924) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 923) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m923 {s : ℕ} (hs : 2508 ≤ s) :
    epeakE s 923 < (1 + (8 / 3) * (2 / 3) ^ 923) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m923

theorem dc_neg_of_ge_m923 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 923)) / 16 + G / (64 * 3 ^ 923))
        + epeakE s 923)
    (hs : 2508 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m923

theorem threshold_m924 : epeakE 2510 924 < (1 + (8 / 3) * (2 / 3) ^ 924) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2510) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2510) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2510 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 923) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 924) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 925) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 924) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m924 {s : ℕ} (hs : 2510 ≤ s) :
    epeakE s 924 < (1 + (8 / 3) * (2 / 3) ^ 924) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m924

theorem dc_neg_of_ge_m924 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 924)) / 16 + G / (64 * 3 ^ 924))
        + epeakE s 924)
    (hs : 2510 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m924

theorem threshold_m925 : epeakE 2513 925 < (1 + (8 / 3) * (2 / 3) ^ 925) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2513) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2513) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2513 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 924) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 925) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 926) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 925) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m925 {s : ℕ} (hs : 2513 ≤ s) :
    epeakE s 925 < (1 + (8 / 3) * (2 / 3) ^ 925) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m925

theorem dc_neg_of_ge_m925 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 925)) / 16 + G / (64 * 3 ^ 925))
        + epeakE s 925)
    (hs : 2513 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m925

theorem threshold_m926 : epeakE 2516 926 < (1 + (8 / 3) * (2 / 3) ^ 926) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2516) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2516) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2516 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 925) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 926) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 927) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 926) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m926 {s : ℕ} (hs : 2516 ≤ s) :
    epeakE s 926 < (1 + (8 / 3) * (2 / 3) ^ 926) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m926

theorem dc_neg_of_ge_m926 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 926)) / 16 + G / (64 * 3 ^ 926))
        + epeakE s 926)
    (hs : 2516 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m926

theorem threshold_m927 : epeakE 2519 927 < (1 + (8 / 3) * (2 / 3) ^ 927) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2519) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2519) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2519 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 926) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 927) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 928) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 927) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m927 {s : ℕ} (hs : 2519 ≤ s) :
    epeakE s 927 < (1 + (8 / 3) * (2 / 3) ^ 927) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m927

theorem dc_neg_of_ge_m927 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 927)) / 16 + G / (64 * 3 ^ 927))
        + epeakE s 927)
    (hs : 2519 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m927

end CollatzConjecture.EPeakDcThresholdsExt115
