import Collatz.Community.Ledger.EPeakDcThresholdsExt106

-- [lean-e] dc sign thresholds m=896..903 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt106; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt112

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m896 : epeakE 2435 896 < (1 + (8 / 3) * (2 / 3) ^ 896) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2435) = (((108 / 125 : ℝ)) ^ 128) ^ 19 * ((108 / 125 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2435) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2435 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 895) = (((2 : ℝ)) ^ 128) ^ 6 * ((2 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 896) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 897) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 896) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m896 {s : ℕ} (hs : 2435 ≤ s) :
    epeakE s 896 < (1 + (8 / 3) * (2 / 3) ^ 896) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m896

theorem dc_neg_of_ge_m896 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 896)) / 16 + G / (64 * 3 ^ 896))
        + epeakE s 896)
    (hs : 2435 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m896


theorem threshold_m897 : epeakE 2437 897 < (1 + (8 / 3) * (2 / 3) ^ 897) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2437) = (((108 / 125 : ℝ)) ^ 128) ^ 19 * ((108 / 125 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2437) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2437 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 896) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 897) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 898) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 897) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m897 {s : ℕ} (hs : 2437 ≤ s) :
    epeakE s 897 < (1 + (8 / 3) * (2 / 3) ^ 897) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m897

theorem dc_neg_of_ge_m897 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 897)) / 16 + G / (64 * 3 ^ 897))
        + epeakE s 897)
    (hs : 2437 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m897


theorem threshold_m898 : epeakE 2440 898 < (1 + (8 / 3) * (2 / 3) ^ 898) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2440) = (((108 / 125 : ℝ)) ^ 128) ^ 19 * ((108 / 125 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2440) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2440 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 897) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 898) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 899) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 898) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m898 {s : ℕ} (hs : 2440 ≤ s) :
    epeakE s 898 < (1 + (8 / 3) * (2 / 3) ^ 898) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m898

theorem dc_neg_of_ge_m898 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 898)) / 16 + G / (64 * 3 ^ 898))
        + epeakE s 898)
    (hs : 2440 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m898


theorem threshold_m899 : epeakE 2443 899 < (1 + (8 / 3) * (2 / 3) ^ 899) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2443) = (((108 / 125 : ℝ)) ^ 128) ^ 19 * ((108 / 125 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2443) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2443 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 898) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 899) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 900) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 899) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m899 {s : ℕ} (hs : 2443 ≤ s) :
    epeakE s 899 < (1 + (8 / 3) * (2 / 3) ^ 899) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m899

theorem dc_neg_of_ge_m899 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 899)) / 16 + G / (64 * 3 ^ 899))
        + epeakE s 899)
    (hs : 2443 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m899


theorem threshold_m900 : epeakE 2445 900 < (1 + (8 / 3) * (2 / 3) ^ 900) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2445) = (((108 / 125 : ℝ)) ^ 128) ^ 19 * ((108 / 125 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2445) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2445 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 899) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 900) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 901) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 900) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m900 {s : ℕ} (hs : 2445 ≤ s) :
    epeakE s 900 < (1 + (8 / 3) * (2 / 3) ^ 900) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m900

theorem dc_neg_of_ge_m900 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 900)) / 16 + G / (64 * 3 ^ 900))
        + epeakE s 900)
    (hs : 2445 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m900


theorem threshold_m901 : epeakE 2448 901 < (1 + (8 / 3) * (2 / 3) ^ 901) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2448) = (((108 / 125 : ℝ)) ^ 128) ^ 19 * ((108 / 125 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2448) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2448 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 900) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 901) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 902) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 901) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m901 {s : ℕ} (hs : 2448 ≤ s) :
    epeakE s 901 < (1 + (8 / 3) * (2 / 3) ^ 901) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m901

theorem dc_neg_of_ge_m901 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 901)) / 16 + G / (64 * 3 ^ 901))
        + epeakE s 901)
    (hs : 2448 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m901


theorem threshold_m902 : epeakE 2451 902 < (1 + (8 / 3) * (2 / 3) ^ 902) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2451) = (((108 / 125 : ℝ)) ^ 128) ^ 19 * ((108 / 125 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2451) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2451 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 901) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 902) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 903) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 902) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m902 {s : ℕ} (hs : 2451 ≤ s) :
    epeakE s 902 < (1 + (8 / 3) * (2 / 3) ^ 902) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m902

theorem dc_neg_of_ge_m902 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 902)) / 16 + G / (64 * 3 ^ 902))
        + epeakE s 902)
    (hs : 2451 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m902


theorem threshold_m903 : epeakE 2454 903 < (1 + (8 / 3) * (2 / 3) ^ 903) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2454) = (((108 / 125 : ℝ)) ^ 128) ^ 19 * ((108 / 125 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2454) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2454 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 902) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 903) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 904) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 903) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m903 {s : ℕ} (hs : 2454 ≤ s) :
    epeakE s 903 < (1 + (8 / 3) * (2 / 3) ^ 903) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m903

theorem dc_neg_of_ge_m903 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 903)) / 16 + G / (64 * 3 ^ 903))
        + epeakE s 903)
    (hs : 2454 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m903


end CollatzConjecture.EPeakDcThresholdsExt112
