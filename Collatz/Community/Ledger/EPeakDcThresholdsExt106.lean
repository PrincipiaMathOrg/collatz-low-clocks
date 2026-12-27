import Collatz.Community.Ledger.EPeakDcThresholdsExt101

-- [lean-e] dc sign thresholds m=848..855 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt101; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt106

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m848 : epeakE 2305 848 < (1 + (8 / 3) * (2 / 3) ^ 848) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2305) = (((108 / 125 : ℝ)) ^ 128) ^ 18 * ((108 / 125 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2305) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2305 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 847) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 848) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 849) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 848) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m848 {s : ℕ} (hs : 2305 ≤ s) :
    epeakE s 848 < (1 + (8 / 3) * (2 / 3) ^ 848) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m848

theorem dc_neg_of_ge_m848 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 848)) / 16 + G / (64 * 3 ^ 848))
        + epeakE s 848)
    (hs : 2305 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m848


theorem threshold_m849 : epeakE 2307 849 < (1 + (8 / 3) * (2 / 3) ^ 849) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2307) = (((108 / 125 : ℝ)) ^ 128) ^ 18 * ((108 / 125 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2307) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2307 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 848) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 849) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 850) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 849) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m849 {s : ℕ} (hs : 2307 ≤ s) :
    epeakE s 849 < (1 + (8 / 3) * (2 / 3) ^ 849) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m849

theorem dc_neg_of_ge_m849 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 849)) / 16 + G / (64 * 3 ^ 849))
        + epeakE s 849)
    (hs : 2307 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m849


theorem threshold_m850 : epeakE 2310 850 < (1 + (8 / 3) * (2 / 3) ^ 850) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2310) = (((108 / 125 : ℝ)) ^ 128) ^ 18 * ((108 / 125 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2310) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2310 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 849) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 850) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 851) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 850) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m850 {s : ℕ} (hs : 2310 ≤ s) :
    epeakE s 850 < (1 + (8 / 3) * (2 / 3) ^ 850) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m850

theorem dc_neg_of_ge_m850 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 850)) / 16 + G / (64 * 3 ^ 850))
        + epeakE s 850)
    (hs : 2310 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m850


theorem threshold_m851 : epeakE 2313 851 < (1 + (8 / 3) * (2 / 3) ^ 851) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2313) = (((108 / 125 : ℝ)) ^ 128) ^ 18 * ((108 / 125 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2313) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2313 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 850) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 851) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 852) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 851) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m851 {s : ℕ} (hs : 2313 ≤ s) :
    epeakE s 851 < (1 + (8 / 3) * (2 / 3) ^ 851) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m851

theorem dc_neg_of_ge_m851 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 851)) / 16 + G / (64 * 3 ^ 851))
        + epeakE s 851)
    (hs : 2313 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m851


theorem threshold_m852 : epeakE 2315 852 < (1 + (8 / 3) * (2 / 3) ^ 852) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2315) = (((108 / 125 : ℝ)) ^ 128) ^ 18 * ((108 / 125 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2315) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2315 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 851) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 852) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 853) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 852) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m852 {s : ℕ} (hs : 2315 ≤ s) :
    epeakE s 852 < (1 + (8 / 3) * (2 / 3) ^ 852) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m852

theorem dc_neg_of_ge_m852 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 852)) / 16 + G / (64 * 3 ^ 852))
        + epeakE s 852)
    (hs : 2315 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m852


theorem threshold_m853 : epeakE 2318 853 < (1 + (8 / 3) * (2 / 3) ^ 853) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2318) = (((108 / 125 : ℝ)) ^ 128) ^ 18 * ((108 / 125 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2318) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2318 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 852) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 853) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 854) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 853) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m853 {s : ℕ} (hs : 2318 ≤ s) :
    epeakE s 853 < (1 + (8 / 3) * (2 / 3) ^ 853) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m853

theorem dc_neg_of_ge_m853 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 853)) / 16 + G / (64 * 3 ^ 853))
        + epeakE s 853)
    (hs : 2318 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m853


theorem threshold_m854 : epeakE 2321 854 < (1 + (8 / 3) * (2 / 3) ^ 854) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2321) = (((108 / 125 : ℝ)) ^ 128) ^ 18 * ((108 / 125 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2321) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2321 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 853) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 854) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 855) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 854) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m854 {s : ℕ} (hs : 2321 ≤ s) :
    epeakE s 854 < (1 + (8 / 3) * (2 / 3) ^ 854) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m854

theorem dc_neg_of_ge_m854 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 854)) / 16 + G / (64 * 3 ^ 854))
        + epeakE s 854)
    (hs : 2321 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m854


theorem threshold_m855 : epeakE 2324 855 < (1 + (8 / 3) * (2 / 3) ^ 855) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2324) = (((108 / 125 : ℝ)) ^ 128) ^ 18 * ((108 / 125 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2324) = (((2 / 3 : ℝ)) ^ 128) ^ 18 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2324 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 854) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 855) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 856) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 855) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m855 {s : ℕ} (hs : 2324 ≤ s) :
    epeakE s 855 < (1 + (8 / 3) * (2 / 3) ^ 855) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m855

theorem dc_neg_of_ge_m855 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 855)) / 16 + G / (64 * 3 ^ 855))
        + epeakE s 855)
    (hs : 2324 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m855


end CollatzConjecture.EPeakDcThresholdsExt106
