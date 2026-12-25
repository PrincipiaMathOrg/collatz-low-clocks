import Collatz.Community.Ledger.EPeakDcThresholdsExt62

/- [lean-e] dc sign thresholds m=504..511 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt63

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m504 : epeakE 1372 504 < (1 + (8 / 3) * (2 / 3) ^ 504) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1372) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1372) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 504) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 504) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1372 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (504 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (504 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m504 {s : ℕ} (hs : 1372 ≤ s) :
    epeakE s 504 < (1 + (8 / 3) * (2 / 3) ^ 504) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m504

theorem dc_neg_of_ge_m504 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 504)) / 16 + G / (64 * 3 ^ 504))
        + epeakE s 504)
    (hs : 1372 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m504

theorem threshold_m505 : epeakE 1375 505 < (1 + (8 / 3) * (2 / 3) ^ 505) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1375) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1375) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 505) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 505) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1375 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (505 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (505 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m505 {s : ℕ} (hs : 1375 ≤ s) :
    epeakE s 505 < (1 + (8 / 3) * (2 / 3) ^ 505) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m505

theorem dc_neg_of_ge_m505 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 505)) / 16 + G / (64 * 3 ^ 505))
        + epeakE s 505)
    (hs : 1375 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m505

theorem threshold_m506 : epeakE 1378 506 < (1 + (8 / 3) * (2 / 3) ^ 506) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1378) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1378) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 506) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 506) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1378 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (506 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (506 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m506 {s : ℕ} (hs : 1378 ≤ s) :
    epeakE s 506 < (1 + (8 / 3) * (2 / 3) ^ 506) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m506

theorem dc_neg_of_ge_m506 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 506)) / 16 + G / (64 * 3 ^ 506))
        + epeakE s 506)
    (hs : 1378 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m506

theorem threshold_m507 : epeakE 1381 507 < (1 + (8 / 3) * (2 / 3) ^ 507) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1381) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1381) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 507) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 507) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1381 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (507 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (507 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m507 {s : ℕ} (hs : 1381 ≤ s) :
    epeakE s 507 < (1 + (8 / 3) * (2 / 3) ^ 507) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m507

theorem dc_neg_of_ge_m507 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 507)) / 16 + G / (64 * 3 ^ 507))
        + epeakE s 507)
    (hs : 1381 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m507

theorem threshold_m508 : epeakE 1383 508 < (1 + (8 / 3) * (2 / 3) ^ 508) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1383) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1383) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 508) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 508) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1383 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (508 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (508 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m508 {s : ℕ} (hs : 1383 ≤ s) :
    epeakE s 508 < (1 + (8 / 3) * (2 / 3) ^ 508) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m508

theorem dc_neg_of_ge_m508 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 508)) / 16 + G / (64 * 3 ^ 508))
        + epeakE s 508)
    (hs : 1383 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m508

theorem threshold_m509 : epeakE 1386 509 < (1 + (8 / 3) * (2 / 3) ^ 509) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1386) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1386) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 509) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 509) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1386 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (509 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (509 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m509 {s : ℕ} (hs : 1386 ≤ s) :
    epeakE s 509 < (1 + (8 / 3) * (2 / 3) ^ 509) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m509

theorem dc_neg_of_ge_m509 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 509)) / 16 + G / (64 * 3 ^ 509))
        + epeakE s 509)
    (hs : 1386 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m509

theorem threshold_m510 : epeakE 1389 510 < (1 + (8 / 3) * (2 / 3) ^ 510) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1389) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1389) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 510) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 510) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1389 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (510 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (510 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m510 {s : ℕ} (hs : 1389 ≤ s) :
    epeakE s 510 < (1 + (8 / 3) * (2 / 3) ^ 510) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m510

theorem dc_neg_of_ge_m510 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 510)) / 16 + G / (64 * 3 ^ 510))
        + epeakE s 510)
    (hs : 1389 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m510

theorem threshold_m511 : epeakE 1391 511 < (1 + (8 / 3) * (2 / 3) ^ 511) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1391) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1391) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 511) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 511) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1391 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (511 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (511 + 1)) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m511 {s : ℕ} (hs : 1391 ≤ s) :
    epeakE s 511 < (1 + (8 / 3) * (2 / 3) ^ 511) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m511

theorem dc_neg_of_ge_m511 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 511)) / 16 + G / (64 * 3 ^ 511))
        + epeakE s 511)
    (hs : 1391 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m511

end CollatzConjecture.EPeakDcThresholdsExt63
