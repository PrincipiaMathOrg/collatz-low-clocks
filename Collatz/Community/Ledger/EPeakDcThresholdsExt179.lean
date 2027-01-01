import Collatz.Community.Ledger.EPeakDcThresholdsExt173

/- [lean-e] dc sign thresholds m=1432..1439 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext174-178 held unlanded at claim time, imports landed Ext173 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt179

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1432 : epeakE 3887 1432 < (1 + (8 / 3) * (2 / 3) ^ 1432) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3887) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3887) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3887 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1431) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1432) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1433) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1432) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1432 {s : ℕ} (hs : 3887 ≤ s) :
    epeakE s 1432 < (1 + (8 / 3) * (2 / 3) ^ 1432) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1432

theorem dc_neg_of_ge_m1432 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1432)) / 16 + G / (64 * 3 ^ 1432))
        + epeakE s 1432)
    (hs : 3887 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1432

theorem threshold_m1433 : epeakE 3890 1433 < (1 + (8 / 3) * (2 / 3) ^ 1433) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3890) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3890) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3890 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1432) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1433) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1434) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1433) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1433 {s : ℕ} (hs : 3890 ≤ s) :
    epeakE s 1433 < (1 + (8 / 3) * (2 / 3) ^ 1433) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1433

theorem dc_neg_of_ge_m1433 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1433)) / 16 + G / (64 * 3 ^ 1433))
        + epeakE s 1433)
    (hs : 3890 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1433

theorem threshold_m1434 : epeakE 3892 1434 < (1 + (8 / 3) * (2 / 3) ^ 1434) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3892) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3892) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3892 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1433) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1434) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1435) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1434) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1434 {s : ℕ} (hs : 3892 ≤ s) :
    epeakE s 1434 < (1 + (8 / 3) * (2 / 3) ^ 1434) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1434

theorem dc_neg_of_ge_m1434 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1434)) / 16 + G / (64 * 3 ^ 1434))
        + epeakE s 1434)
    (hs : 3892 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1434

theorem threshold_m1435 : epeakE 3895 1435 < (1 + (8 / 3) * (2 / 3) ^ 1435) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3895) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3895) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3895 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1434) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1435) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1436) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1435) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1435 {s : ℕ} (hs : 3895 ≤ s) :
    epeakE s 1435 < (1 + (8 / 3) * (2 / 3) ^ 1435) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1435

theorem dc_neg_of_ge_m1435 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1435)) / 16 + G / (64 * 3 ^ 1435))
        + epeakE s 1435)
    (hs : 3895 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1435

theorem threshold_m1436 : epeakE 3898 1436 < (1 + (8 / 3) * (2 / 3) ^ 1436) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3898) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3898) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3898 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1435) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1436) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1437) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1436) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1436 {s : ℕ} (hs : 3898 ≤ s) :
    epeakE s 1436 < (1 + (8 / 3) * (2 / 3) ^ 1436) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1436

theorem dc_neg_of_ge_m1436 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1436)) / 16 + G / (64 * 3 ^ 1436))
        + epeakE s 1436)
    (hs : 3898 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1436

theorem threshold_m1437 : epeakE 3900 1437 < (1 + (8 / 3) * (2 / 3) ^ 1437) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3900) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3900) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3900 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1436) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1437) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1438) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1437) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1437 {s : ℕ} (hs : 3900 ≤ s) :
    epeakE s 1437 < (1 + (8 / 3) * (2 / 3) ^ 1437) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1437

theorem dc_neg_of_ge_m1437 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1437)) / 16 + G / (64 * 3 ^ 1437))
        + epeakE s 1437)
    (hs : 3900 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1437

theorem threshold_m1438 : epeakE 3903 1438 < (1 + (8 / 3) * (2 / 3) ^ 1438) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3903) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3903) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3903 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1437) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1438) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1439) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1438) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1438 {s : ℕ} (hs : 3903 ≤ s) :
    epeakE s 1438 < (1 + (8 / 3) * (2 / 3) ^ 1438) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1438

theorem dc_neg_of_ge_m1438 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1438)) / 16 + G / (64 * 3 ^ 1438))
        + epeakE s 1438)
    (hs : 3903 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1438

theorem threshold_m1439 : epeakE 3906 1439 < (1 + (8 / 3) * (2 / 3) ^ 1439) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3906) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3906) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3906 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1438) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1439) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1440) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1439) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1439 {s : ℕ} (hs : 3906 ≤ s) :
    epeakE s 1439 < (1 + (8 / 3) * (2 / 3) ^ 1439) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1439

theorem dc_neg_of_ge_m1439 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1439)) / 16 + G / (64 * 3 ^ 1439))
        + epeakE s 1439)
    (hs : 3906 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1439

end CollatzConjecture.EPeakDcThresholdsExt179
