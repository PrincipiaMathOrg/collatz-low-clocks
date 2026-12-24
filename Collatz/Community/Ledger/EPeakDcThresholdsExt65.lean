import Collatz.Community.Ledger.EPeakDcThresholdsExt64

/- [lean-e] dc sign thresholds m=520..527 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt65

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m520 : epeakE 1416 520 < (1 + (8 / 3) * (2 / 3) ^ 520) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1416) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1416) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1416 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 519) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 520) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 521) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 520) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m520 {s : ℕ} (hs : 1416 ≤ s) :
    epeakE s 520 < (1 + (8 / 3) * (2 / 3) ^ 520) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m520

theorem dc_neg_of_ge_m520 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 520)) / 16 + G / (64 * 3 ^ 520))
        + epeakE s 520)
    (hs : 1416 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m520

theorem threshold_m521 : epeakE 1419 521 < (1 + (8 / 3) * (2 / 3) ^ 521) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1419) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1419) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1419 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 520) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 521) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 522) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 521) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m521 {s : ℕ} (hs : 1419 ≤ s) :
    epeakE s 521 < (1 + (8 / 3) * (2 / 3) ^ 521) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m521

theorem dc_neg_of_ge_m521 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 521)) / 16 + G / (64 * 3 ^ 521))
        + epeakE s 521)
    (hs : 1419 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m521

theorem threshold_m522 : epeakE 1421 522 < (1 + (8 / 3) * (2 / 3) ^ 522) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1421) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1421) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1421 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 521) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 522) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 523) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 522) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m522 {s : ℕ} (hs : 1421 ≤ s) :
    epeakE s 522 < (1 + (8 / 3) * (2 / 3) ^ 522) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m522

theorem dc_neg_of_ge_m522 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 522)) / 16 + G / (64 * 3 ^ 522))
        + epeakE s 522)
    (hs : 1421 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m522

theorem threshold_m523 : epeakE 1424 523 < (1 + (8 / 3) * (2 / 3) ^ 523) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1424) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1424) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1424 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 522) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 523) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 524) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 523) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m523 {s : ℕ} (hs : 1424 ≤ s) :
    epeakE s 523 < (1 + (8 / 3) * (2 / 3) ^ 523) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m523

theorem dc_neg_of_ge_m523 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 523)) / 16 + G / (64 * 3 ^ 523))
        + epeakE s 523)
    (hs : 1424 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m523

theorem threshold_m524 : epeakE 1427 524 < (1 + (8 / 3) * (2 / 3) ^ 524) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1427) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1427) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1427 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 523) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 524) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 525) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 524) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m524 {s : ℕ} (hs : 1427 ≤ s) :
    epeakE s 524 < (1 + (8 / 3) * (2 / 3) ^ 524) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m524

theorem dc_neg_of_ge_m524 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 524)) / 16 + G / (64 * 3 ^ 524))
        + epeakE s 524)
    (hs : 1427 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m524

theorem threshold_m525 : epeakE 1429 525 < (1 + (8 / 3) * (2 / 3) ^ 525) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1429) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1429) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1429 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 524) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 525) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 526) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 525) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m525 {s : ℕ} (hs : 1429 ≤ s) :
    epeakE s 525 < (1 + (8 / 3) * (2 / 3) ^ 525) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m525

theorem dc_neg_of_ge_m525 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 525)) / 16 + G / (64 * 3 ^ 525))
        + epeakE s 525)
    (hs : 1429 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m525

theorem threshold_m526 : epeakE 1432 526 < (1 + (8 / 3) * (2 / 3) ^ 526) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1432) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1432) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1432 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 525) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 526) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 527) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 526) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m526 {s : ℕ} (hs : 1432 ≤ s) :
    epeakE s 526 < (1 + (8 / 3) * (2 / 3) ^ 526) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m526

theorem dc_neg_of_ge_m526 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 526)) / 16 + G / (64 * 3 ^ 526))
        + epeakE s 526)
    (hs : 1432 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m526

theorem threshold_m527 : epeakE 1435 527 < (1 + (8 / 3) * (2 / 3) ^ 527) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1435) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1435) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1435 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 526) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 527) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 528) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 527) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m527 {s : ℕ} (hs : 1435 ≤ s) :
    epeakE s 527 < (1 + (8 / 3) * (2 / 3) ^ 527) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m527

theorem dc_neg_of_ge_m527 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 527)) / 16 + G / (64 * 3 ^ 527))
        + epeakE s 527)
    (hs : 1435 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m527

end CollatzConjecture.EPeakDcThresholdsExt65
