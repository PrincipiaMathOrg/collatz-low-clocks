import Collatz.Community.Ledger.EPeakDcThresholdsExt98

-- [lean-e] dc sign thresholds m=808..815 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt98; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt101

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m808 : epeakE 2196 808 < (1 + (8 / 3) * (2 / 3) ^ 808) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2196) = (((108 / 125 : ℝ)) ^ 128) ^ 17 * ((108 / 125 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2196) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2196 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 807) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 808) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 809) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 808) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m808 {s : ℕ} (hs : 2196 ≤ s) :
    epeakE s 808 < (1 + (8 / 3) * (2 / 3) ^ 808) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m808

theorem dc_neg_of_ge_m808 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 808)) / 16 + G / (64 * 3 ^ 808))
        + epeakE s 808)
    (hs : 2196 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m808


theorem threshold_m809 : epeakE 2199 809 < (1 + (8 / 3) * (2 / 3) ^ 809) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2199) = (((108 / 125 : ℝ)) ^ 128) ^ 17 * ((108 / 125 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2199) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2199 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 808) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 809) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 810) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 809) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m809 {s : ℕ} (hs : 2199 ≤ s) :
    epeakE s 809 < (1 + (8 / 3) * (2 / 3) ^ 809) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m809

theorem dc_neg_of_ge_m809 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 809)) / 16 + G / (64 * 3 ^ 809))
        + epeakE s 809)
    (hs : 2199 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m809


theorem threshold_m810 : epeakE 2202 810 < (1 + (8 / 3) * (2 / 3) ^ 810) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2202) = (((108 / 125 : ℝ)) ^ 128) ^ 17 * ((108 / 125 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2202) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2202 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 809) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 810) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 811) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 810) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m810 {s : ℕ} (hs : 2202 ≤ s) :
    epeakE s 810 < (1 + (8 / 3) * (2 / 3) ^ 810) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m810

theorem dc_neg_of_ge_m810 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 810)) / 16 + G / (64 * 3 ^ 810))
        + epeakE s 810)
    (hs : 2202 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m810


theorem threshold_m811 : epeakE 2204 811 < (1 + (8 / 3) * (2 / 3) ^ 811) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2204) = (((108 / 125 : ℝ)) ^ 128) ^ 17 * ((108 / 125 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2204) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2204 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 810) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 811) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 812) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 811) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m811 {s : ℕ} (hs : 2204 ≤ s) :
    epeakE s 811 < (1 + (8 / 3) * (2 / 3) ^ 811) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m811

theorem dc_neg_of_ge_m811 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 811)) / 16 + G / (64 * 3 ^ 811))
        + epeakE s 811)
    (hs : 2204 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m811


theorem threshold_m812 : epeakE 2207 812 < (1 + (8 / 3) * (2 / 3) ^ 812) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2207) = (((108 / 125 : ℝ)) ^ 128) ^ 17 * ((108 / 125 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2207) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2207 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 811) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 43 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 812) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 813) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 812) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m812 {s : ℕ} (hs : 2207 ≤ s) :
    epeakE s 812 < (1 + (8 / 3) * (2 / 3) ^ 812) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m812

theorem dc_neg_of_ge_m812 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 812)) / 16 + G / (64 * 3 ^ 812))
        + epeakE s 812)
    (hs : 2207 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m812


theorem threshold_m813 : epeakE 2210 813 < (1 + (8 / 3) * (2 / 3) ^ 813) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2210) = (((108 / 125 : ℝ)) ^ 128) ^ 17 * ((108 / 125 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2210) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2210 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 812) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 813) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 814) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 813) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m813 {s : ℕ} (hs : 2210 ≤ s) :
    epeakE s 813 < (1 + (8 / 3) * (2 / 3) ^ 813) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m813

theorem dc_neg_of_ge_m813 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 813)) / 16 + G / (64 * 3 ^ 813))
        + epeakE s 813)
    (hs : 2210 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m813


theorem threshold_m814 : epeakE 2212 814 < (1 + (8 / 3) * (2 / 3) ^ 814) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2212) = (((108 / 125 : ℝ)) ^ 128) ^ 17 * ((108 / 125 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2212) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2212 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 813) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 814) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 815) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 814) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m814 {s : ℕ} (hs : 2212 ≤ s) :
    epeakE s 814 < (1 + (8 / 3) * (2 / 3) ^ 814) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m814

theorem dc_neg_of_ge_m814 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 814)) / 16 + G / (64 * 3 ^ 814))
        + epeakE s 814)
    (hs : 2212 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m814


theorem threshold_m815 : epeakE 2215 815 < (1 + (8 / 3) * (2 / 3) ^ 815) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2215) = (((108 / 125 : ℝ)) ^ 128) ^ 17 * ((108 / 125 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2215) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2215 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 814) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 815) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 816) = (((3 : ℝ)) ^ 128) ^ 6 * ((3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 815) = (((2 / 3 : ℝ)) ^ 128) ^ 6 * ((2 / 3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m815 {s : ℕ} (hs : 2215 ≤ s) :
    epeakE s 815 < (1 + (8 / 3) * (2 / 3) ^ 815) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m815

theorem dc_neg_of_ge_m815 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 815)) / 16 + G / (64 * 3 ^ 815))
        + epeakE s 815)
    (hs : 2215 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m815


end CollatzConjecture.EPeakDcThresholdsExt101
