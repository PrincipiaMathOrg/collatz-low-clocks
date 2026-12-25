import Collatz.Community.Ledger.EPeakDcThresholdsExt65

/- [lean-e] dc sign thresholds m=536..543 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Ext66 unlanded, importing landed Ext65; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt67

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m536 : epeakE 1459 536 < (1 + (8 / 3) * (2 / 3) ^ 536) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1459) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1459) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1459 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 535) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 536) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 537) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 536) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m536 {s : ℕ} (hs : 1459 ≤ s) :
    epeakE s 536 < (1 + (8 / 3) * (2 / 3) ^ 536) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m536

theorem dc_neg_of_ge_m536 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 536)) / 16 + G / (64 * 3 ^ 536))
        + epeakE s 536)
    (hs : 1459 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m536

theorem threshold_m537 : epeakE 1462 537 < (1 + (8 / 3) * (2 / 3) ^ 537) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1462) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1462) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1462 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 536) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 537) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 538) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 537) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m537 {s : ℕ} (hs : 1462 ≤ s) :
    epeakE s 537 < (1 + (8 / 3) * (2 / 3) ^ 537) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m537

theorem dc_neg_of_ge_m537 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 537)) / 16 + G / (64 * 3 ^ 537))
        + epeakE s 537)
    (hs : 1462 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m537

theorem threshold_m538 : epeakE 1465 538 < (1 + (8 / 3) * (2 / 3) ^ 538) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1465) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1465) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1465 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 537) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 538) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 539) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 538) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m538 {s : ℕ} (hs : 1465 ≤ s) :
    epeakE s 538 < (1 + (8 / 3) * (2 / 3) ^ 538) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m538

theorem dc_neg_of_ge_m538 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 538)) / 16 + G / (64 * 3 ^ 538))
        + epeakE s 538)
    (hs : 1465 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m538

theorem threshold_m539 : epeakE 1467 539 < (1 + (8 / 3) * (2 / 3) ^ 539) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1467) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1467) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1467 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 538) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 539) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 540) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 539) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m539 {s : ℕ} (hs : 1467 ≤ s) :
    epeakE s 539 < (1 + (8 / 3) * (2 / 3) ^ 539) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m539

theorem dc_neg_of_ge_m539 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 539)) / 16 + G / (64 * 3 ^ 539))
        + epeakE s 539)
    (hs : 1467 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m539

theorem threshold_m540 : epeakE 1470 540 < (1 + (8 / 3) * (2 / 3) ^ 540) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1470) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1470) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1470 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 539) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 540) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 541) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 540) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m540 {s : ℕ} (hs : 1470 ≤ s) :
    epeakE s 540 < (1 + (8 / 3) * (2 / 3) ^ 540) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m540

theorem dc_neg_of_ge_m540 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 540)) / 16 + G / (64 * 3 ^ 540))
        + epeakE s 540)
    (hs : 1470 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m540

theorem threshold_m541 : epeakE 1473 541 < (1 + (8 / 3) * (2 / 3) ^ 541) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1473) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1473) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1473 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 540) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 541) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 542) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 541) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m541 {s : ℕ} (hs : 1473 ≤ s) :
    epeakE s 541 < (1 + (8 / 3) * (2 / 3) ^ 541) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m541

theorem dc_neg_of_ge_m541 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 541)) / 16 + G / (64 * 3 ^ 541))
        + epeakE s 541)
    (hs : 1473 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m541

theorem threshold_m542 : epeakE 1475 542 < (1 + (8 / 3) * (2 / 3) ^ 542) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1475) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1475) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1475 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 541) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 542) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 543) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 542) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m542 {s : ℕ} (hs : 1475 ≤ s) :
    epeakE s 542 < (1 + (8 / 3) * (2 / 3) ^ 542) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m542

theorem dc_neg_of_ge_m542 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 542)) / 16 + G / (64 * 3 ^ 542))
        + epeakE s 542)
    (hs : 1475 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m542

theorem threshold_m543 : epeakE 1478 543 < (1 + (8 / 3) * (2 / 3) ^ 543) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1478) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1478) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1478 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 542) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 543) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 544) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 543) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m543 {s : ℕ} (hs : 1478 ≤ s) :
    epeakE s 543 < (1 + (8 / 3) * (2 / 3) ^ 543) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m543

theorem dc_neg_of_ge_m543 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 543)) / 16 + G / (64 * 3 ^ 543))
        + epeakE s 543)
    (hs : 1478 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m543

end CollatzConjecture.EPeakDcThresholdsExt67
