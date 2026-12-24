import Collatz.Community.Ledger.EPeakDcThresholdsExt87

-- [lean-e] dc sign thresholds m=784..791 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt87; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt98

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m784 : epeakE 2131 784 < (1 + (8 / 3) * (2 / 3) ^ 784) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2131) = (((108 / 125 : ℝ)) ^ 128) ^ 16 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2131) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2131 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 783) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 784) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 785) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 784) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m784 {s : ℕ} (hs : 2131 ≤ s) :
    epeakE s 784 < (1 + (8 / 3) * (2 / 3) ^ 784) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m784

theorem dc_neg_of_ge_m784 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 784)) / 16 + G / (64 * 3 ^ 784))
        + epeakE s 784)
    (hs : 2131 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m784


theorem threshold_m785 : epeakE 2134 785 < (1 + (8 / 3) * (2 / 3) ^ 785) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2134) = (((108 / 125 : ℝ)) ^ 128) ^ 16 * ((108 / 125 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2134) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2134 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 784) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 785) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 786) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 785) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m785 {s : ℕ} (hs : 2134 ≤ s) :
    epeakE s 785 < (1 + (8 / 3) * (2 / 3) ^ 785) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m785

theorem dc_neg_of_ge_m785 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 785)) / 16 + G / (64 * 3 ^ 785))
        + epeakE s 785)
    (hs : 2134 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m785


theorem threshold_m786 : epeakE 2137 786 < (1 + (8 / 3) * (2 / 3) ^ 786) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2137) = (((108 / 125 : ℝ)) ^ 128) ^ 16 * ((108 / 125 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2137) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2137 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 785) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 786) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 787) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 786) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m786 {s : ℕ} (hs : 2137 ≤ s) :
    epeakE s 786 < (1 + (8 / 3) * (2 / 3) ^ 786) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m786

theorem dc_neg_of_ge_m786 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 786)) / 16 + G / (64 * 3 ^ 786))
        + epeakE s 786)
    (hs : 2137 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m786


theorem threshold_m787 : epeakE 2139 787 < (1 + (8 / 3) * (2 / 3) ^ 787) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2139) = (((108 / 125 : ℝ)) ^ 128) ^ 16 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2139) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2139 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 786) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 787) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 788) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 787) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m787 {s : ℕ} (hs : 2139 ≤ s) :
    epeakE s 787 < (1 + (8 / 3) * (2 / 3) ^ 787) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m787

theorem dc_neg_of_ge_m787 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 787)) / 16 + G / (64 * 3 ^ 787))
        + epeakE s 787)
    (hs : 2139 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m787


theorem threshold_m788 : epeakE 2142 788 < (1 + (8 / 3) * (2 / 3) ^ 788) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2142) = (((108 / 125 : ℝ)) ^ 128) ^ 16 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2142) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2142 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 787) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 788) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 789) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 788) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m788 {s : ℕ} (hs : 2142 ≤ s) :
    epeakE s 788 < (1 + (8 / 3) * (2 / 3) ^ 788) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m788

theorem dc_neg_of_ge_m788 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 788)) / 16 + G / (64 * 3 ^ 788))
        + epeakE s 788)
    (hs : 2142 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m788


theorem threshold_m789 : epeakE 2145 789 < (1 + (8 / 3) * (2 / 3) ^ 789) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2145) = (((108 / 125 : ℝ)) ^ 128) ^ 16 * ((108 / 125 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2145) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2145 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 788) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 789) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 790) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 789) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m789 {s : ℕ} (hs : 2145 ≤ s) :
    epeakE s 789 < (1 + (8 / 3) * (2 / 3) ^ 789) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m789

theorem dc_neg_of_ge_m789 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 789)) / 16 + G / (64 * 3 ^ 789))
        + epeakE s 789)
    (hs : 2145 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m789


theorem threshold_m790 : epeakE 2147 790 < (1 + (8 / 3) * (2 / 3) ^ 790) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2147) = (((108 / 125 : ℝ)) ^ 128) ^ 16 * ((108 / 125 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2147) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2147 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 789) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 790) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 791) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 790) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m790 {s : ℕ} (hs : 2147 ≤ s) :
    epeakE s 790 < (1 + (8 / 3) * (2 / 3) ^ 790) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m790

theorem dc_neg_of_ge_m790 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 790)) / 16 + G / (64 * 3 ^ 790))
        + epeakE s 790)
    (hs : 2147 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m790


theorem threshold_m791 : epeakE 2150 791 < (1 + (8 / 3) * (2 / 3) ^ 791) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2150) = (((108 / 125 : ℝ)) ^ 128) ^ 16 * ((108 / 125 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2150) = (((2 / 3 : ℝ)) ^ 128) ^ 16 * ((2 / 3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2150 + 2)) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 790) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 791) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 792) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 791) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m791 {s : ℕ} (hs : 2150 ≤ s) :
    epeakE s 791 < (1 + (8 / 3) * (2 / 3) ^ 791) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m791

theorem dc_neg_of_ge_m791 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 791)) / 16 + G / (64 * 3 ^ 791))
        + epeakE s 791)
    (hs : 2150 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m791


end CollatzConjecture.EPeakDcThresholdsExt98
