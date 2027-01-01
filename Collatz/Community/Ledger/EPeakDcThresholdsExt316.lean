import Collatz.Community.Ledger.EPeakDcThresholdsExt304

/- [lean-e] dc sign thresholds m=2528..2535 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt304; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt316

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2528 : epeakE 6857 2528 < (1 + (8 / 3) * (2 / 3) ^ 2528) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6857) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6857) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6857 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2527) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2528) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2529) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2528) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2528 {s : ℕ} (hs : 6857 ≤ s) :
    epeakE s 2528 < (1 + (8 / 3) * (2 / 3) ^ 2528) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2528

theorem dc_neg_of_ge_m2528 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2528)) / 16 + G / (64 * 3 ^ 2528))
        + epeakE s 2528)
    (hs : 6857 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2528

theorem threshold_m2529 : epeakE 6859 2529 < (1 + (8 / 3) * (2 / 3) ^ 2529) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6859) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6859) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6859 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2528) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2529) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2530) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2529) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2529 {s : ℕ} (hs : 6859 ≤ s) :
    epeakE s 2529 < (1 + (8 / 3) * (2 / 3) ^ 2529) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2529

theorem dc_neg_of_ge_m2529 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2529)) / 16 + G / (64 * 3 ^ 2529))
        + epeakE s 2529)
    (hs : 6859 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2529

theorem threshold_m2530 : epeakE 6862 2530 < (1 + (8 / 3) * (2 / 3) ^ 2530) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6862) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6862) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6862 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2529) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2530) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2531) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2530) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2530 {s : ℕ} (hs : 6862 ≤ s) :
    epeakE s 2530 < (1 + (8 / 3) * (2 / 3) ^ 2530) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2530

theorem dc_neg_of_ge_m2530 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2530)) / 16 + G / (64 * 3 ^ 2530))
        + epeakE s 2530)
    (hs : 6862 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2530

theorem threshold_m2531 : epeakE 6865 2531 < (1 + (8 / 3) * (2 / 3) ^ 2531) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6865) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6865) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6865 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2530) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2531) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2532) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2531) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2531 {s : ℕ} (hs : 6865 ≤ s) :
    epeakE s 2531 < (1 + (8 / 3) * (2 / 3) ^ 2531) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2531

theorem dc_neg_of_ge_m2531 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2531)) / 16 + G / (64 * 3 ^ 2531))
        + epeakE s 2531)
    (hs : 6865 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2531

theorem threshold_m2532 : epeakE 6867 2532 < (1 + (8 / 3) * (2 / 3) ^ 2532) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6867) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6867) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6867 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2531) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2532) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2533) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2532) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2532 {s : ℕ} (hs : 6867 ≤ s) :
    epeakE s 2532 < (1 + (8 / 3) * (2 / 3) ^ 2532) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2532

theorem dc_neg_of_ge_m2532 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2532)) / 16 + G / (64 * 3 ^ 2532))
        + epeakE s 2532)
    (hs : 6867 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2532

theorem threshold_m2533 : epeakE 6870 2533 < (1 + (8 / 3) * (2 / 3) ^ 2533) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6870) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6870) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6870 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2532) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2533) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2534) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2533) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2533 {s : ℕ} (hs : 6870 ≤ s) :
    epeakE s 2533 < (1 + (8 / 3) * (2 / 3) ^ 2533) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2533

theorem dc_neg_of_ge_m2533 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2533)) / 16 + G / (64 * 3 ^ 2533))
        + epeakE s 2533)
    (hs : 6870 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2533

theorem threshold_m2534 : epeakE 6873 2534 < (1 + (8 / 3) * (2 / 3) ^ 2534) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6873) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6873) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6873 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2533) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2534) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2535) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2534) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2534 {s : ℕ} (hs : 6873 ≤ s) :
    epeakE s 2534 < (1 + (8 / 3) * (2 / 3) ^ 2534) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2534

theorem dc_neg_of_ge_m2534 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2534)) / 16 + G / (64 * 3 ^ 2534))
        + epeakE s 2534)
    (hs : 6873 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2534

theorem threshold_m2535 : epeakE 6875 2535 < (1 + (8 / 3) * (2 / 3) ^ 2535) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6875) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6875) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6875 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2534) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2535) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2536) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2535) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2535 {s : ℕ} (hs : 6875 ≤ s) :
    epeakE s 2535 < (1 + (8 / 3) * (2 / 3) ^ 2535) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2535

theorem dc_neg_of_ge_m2535 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2535)) / 16 + G / (64 * 3 ^ 2535))
        + epeakE s 2535)
    (hs : 6875 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2535

end CollatzConjecture.EPeakDcThresholdsExt316
