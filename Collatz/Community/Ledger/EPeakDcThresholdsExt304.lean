import Collatz.Community.Ledger.EPeakDcThresholdsExt288

/- [lean-e] dc sign thresholds m=2432..2439 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt288; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt304

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2432 : epeakE 6596 2432 < (1 + (8 / 3) * (2 / 3) ^ 2432) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6596) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6596) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6596 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2431) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2432) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2433) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2432) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2432 {s : ℕ} (hs : 6596 ≤ s) :
    epeakE s 2432 < (1 + (8 / 3) * (2 / 3) ^ 2432) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2432

theorem dc_neg_of_ge_m2432 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2432)) / 16 + G / (64 * 3 ^ 2432))
        + epeakE s 2432)
    (hs : 6596 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2432

theorem threshold_m2433 : epeakE 6599 2433 < (1 + (8 / 3) * (2 / 3) ^ 2433) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6599) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6599) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6599 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2432) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2433) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2434) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2433) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2433 {s : ℕ} (hs : 6599 ≤ s) :
    epeakE s 2433 < (1 + (8 / 3) * (2 / 3) ^ 2433) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2433

theorem dc_neg_of_ge_m2433 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2433)) / 16 + G / (64 * 3 ^ 2433))
        + epeakE s 2433)
    (hs : 6599 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2433

theorem threshold_m2434 : epeakE 6602 2434 < (1 + (8 / 3) * (2 / 3) ^ 2434) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6602) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6602) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6602 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2433) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2434) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2435) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2434) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2434 {s : ℕ} (hs : 6602 ≤ s) :
    epeakE s 2434 < (1 + (8 / 3) * (2 / 3) ^ 2434) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2434

theorem dc_neg_of_ge_m2434 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2434)) / 16 + G / (64 * 3 ^ 2434))
        + epeakE s 2434)
    (hs : 6602 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2434

theorem threshold_m2435 : epeakE 6605 2435 < (1 + (8 / 3) * (2 / 3) ^ 2435) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6605) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6605) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6605 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2434) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2435) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2436) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2435) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2435 {s : ℕ} (hs : 6605 ≤ s) :
    epeakE s 2435 < (1 + (8 / 3) * (2 / 3) ^ 2435) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2435

theorem dc_neg_of_ge_m2435 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2435)) / 16 + G / (64 * 3 ^ 2435))
        + epeakE s 2435)
    (hs : 6605 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2435

theorem threshold_m2436 : epeakE 6607 2436 < (1 + (8 / 3) * (2 / 3) ^ 2436) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6607) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6607) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6607 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2435) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2436) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2437) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2436) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2436 {s : ℕ} (hs : 6607 ≤ s) :
    epeakE s 2436 < (1 + (8 / 3) * (2 / 3) ^ 2436) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2436

theorem dc_neg_of_ge_m2436 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2436)) / 16 + G / (64 * 3 ^ 2436))
        + epeakE s 2436)
    (hs : 6607 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2436

theorem threshold_m2437 : epeakE 6610 2437 < (1 + (8 / 3) * (2 / 3) ^ 2437) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6610) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6610) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6610 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2436) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2437) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2438) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2437) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2437 {s : ℕ} (hs : 6610 ≤ s) :
    epeakE s 2437 < (1 + (8 / 3) * (2 / 3) ^ 2437) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2437

theorem dc_neg_of_ge_m2437 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2437)) / 16 + G / (64 * 3 ^ 2437))
        + epeakE s 2437)
    (hs : 6610 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2437

theorem threshold_m2438 : epeakE 6613 2438 < (1 + (8 / 3) * (2 / 3) ^ 2438) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6613) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6613) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6613 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2437) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2438) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2439) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2438) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2438 {s : ℕ} (hs : 6613 ≤ s) :
    epeakE s 2438 < (1 + (8 / 3) * (2 / 3) ^ 2438) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2438

theorem dc_neg_of_ge_m2438 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2438)) / 16 + G / (64 * 3 ^ 2438))
        + epeakE s 2438)
    (hs : 6613 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2438

theorem threshold_m2439 : epeakE 6615 2439 < (1 + (8 / 3) * (2 / 3) ^ 2439) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6615) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6615) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6615 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2438) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2439) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2440) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2439) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2439 {s : ℕ} (hs : 6615 ≤ s) :
    epeakE s 2439 < (1 + (8 / 3) * (2 / 3) ^ 2439) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2439

theorem dc_neg_of_ge_m2439 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2439)) / 16 + G / (64 * 3 ^ 2439))
        + epeakE s 2439)
    (hs : 6615 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2439

end CollatzConjecture.EPeakDcThresholdsExt304
