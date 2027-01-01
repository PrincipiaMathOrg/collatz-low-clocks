import Collatz.Community.Ledger.EPeakDcThresholdsExt298

-- [lean-e] dc sign thresholds m=2480..2487 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt298; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt310

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2480 : epeakE 6726 2480 < (1 + (8 / 3) * (2 / 3) ^ 2480) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6726) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6726) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6726 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2479) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2480) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2481) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2480) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2480 {s : ℕ} (hs : 6726 ≤ s) :
    epeakE s 2480 < (1 + (8 / 3) * (2 / 3) ^ 2480) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2480

theorem dc_neg_of_ge_m2480 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2480)) / 16 + G / (64 * 3 ^ 2480))
        + epeakE s 2480)
    (hs : 6726 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2480


theorem threshold_m2481 : epeakE 6729 2481 < (1 + (8 / 3) * (2 / 3) ^ 2481) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6729) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6729) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6729 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2480) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2481) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2482) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2481) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2481 {s : ℕ} (hs : 6729 ≤ s) :
    epeakE s 2481 < (1 + (8 / 3) * (2 / 3) ^ 2481) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2481

theorem dc_neg_of_ge_m2481 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2481)) / 16 + G / (64 * 3 ^ 2481))
        + epeakE s 2481)
    (hs : 6729 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2481


theorem threshold_m2482 : epeakE 6732 2482 < (1 + (8 / 3) * (2 / 3) ^ 2482) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6732) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6732) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6732 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2481) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2482) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2483) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2482) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2482 {s : ℕ} (hs : 6732 ≤ s) :
    epeakE s 2482 < (1 + (8 / 3) * (2 / 3) ^ 2482) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2482

theorem dc_neg_of_ge_m2482 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2482)) / 16 + G / (64 * 3 ^ 2482))
        + epeakE s 2482)
    (hs : 6732 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2482


theorem threshold_m2483 : epeakE 6735 2483 < (1 + (8 / 3) * (2 / 3) ^ 2483) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6735) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6735) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6735 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2482) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2483) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2484) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2483) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2483 {s : ℕ} (hs : 6735 ≤ s) :
    epeakE s 2483 < (1 + (8 / 3) * (2 / 3) ^ 2483) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2483

theorem dc_neg_of_ge_m2483 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2483)) / 16 + G / (64 * 3 ^ 2483))
        + epeakE s 2483)
    (hs : 6735 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2483


theorem threshold_m2484 : epeakE 6737 2484 < (1 + (8 / 3) * (2 / 3) ^ 2484) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6737) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6737) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6737 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2483) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2484) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2485) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2484) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2484 {s : ℕ} (hs : 6737 ≤ s) :
    epeakE s 2484 < (1 + (8 / 3) * (2 / 3) ^ 2484) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2484

theorem dc_neg_of_ge_m2484 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2484)) / 16 + G / (64 * 3 ^ 2484))
        + epeakE s 2484)
    (hs : 6737 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2484


theorem threshold_m2485 : epeakE 6740 2485 < (1 + (8 / 3) * (2 / 3) ^ 2485) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6740) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6740) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6740 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2484) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2485) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2486) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2485) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2485 {s : ℕ} (hs : 6740 ≤ s) :
    epeakE s 2485 < (1 + (8 / 3) * (2 / 3) ^ 2485) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2485

theorem dc_neg_of_ge_m2485 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2485)) / 16 + G / (64 * 3 ^ 2485))
        + epeakE s 2485)
    (hs : 6740 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2485


theorem threshold_m2486 : epeakE 6743 2486 < (1 + (8 / 3) * (2 / 3) ^ 2486) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6743) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6743) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6743 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2485) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2486) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2487) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2486) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2486 {s : ℕ} (hs : 6743 ≤ s) :
    epeakE s 2486 < (1 + (8 / 3) * (2 / 3) ^ 2486) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2486

theorem dc_neg_of_ge_m2486 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2486)) / 16 + G / (64 * 3 ^ 2486))
        + epeakE s 2486)
    (hs : 6743 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2486


theorem threshold_m2487 : epeakE 6745 2487 < (1 + (8 / 3) * (2 / 3) ^ 2487) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6745) = (((108 / 125 : ℝ)) ^ 128) ^ 52 * ((108 / 125 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6745) = (((2 / 3 : ℝ)) ^ 128) ^ 52 * ((2 / 3 : ℝ)) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6745 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2486) = (((2 : ℝ)) ^ 128) ^ 19 * ((2 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2487) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2488) = (((3 : ℝ)) ^ 128) ^ 19 * ((3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2487) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2487 {s : ℕ} (hs : 6745 ≤ s) :
    epeakE s 2487 < (1 + (8 / 3) * (2 / 3) ^ 2487) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2487

theorem dc_neg_of_ge_m2487 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2487)) / 16 + G / (64 * 3 ^ 2487))
        + epeakE s 2487)
    (hs : 6745 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2487


end CollatzConjecture.EPeakDcThresholdsExt310
