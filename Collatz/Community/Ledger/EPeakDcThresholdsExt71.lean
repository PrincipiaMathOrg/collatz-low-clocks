import Collatz.Community.Ledger.EPeakDcThresholdsExt70

/- [lean-e] dc sign thresholds m=568..575 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. Importing Ext70; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt71

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m568 : epeakE 1546 568 < (1 + (8 / 3) * (2 / 3) ^ 568) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1546) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1546) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1546 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 567) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 568) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 569) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 568) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m568 {s : ℕ} (hs : 1546 ≤ s) :
    epeakE s 568 < (1 + (8 / 3) * (2 / 3) ^ 568) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m568

theorem dc_neg_of_ge_m568 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 568)) / 16 + G / (64 * 3 ^ 568))
        + epeakE s 568)
    (hs : 1546 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m568

theorem threshold_m569 : epeakE 1549 569 < (1 + (8 / 3) * (2 / 3) ^ 569) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1549) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1549) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1549 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 568) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 569) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 570) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 569) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m569 {s : ℕ} (hs : 1549 ≤ s) :
    epeakE s 569 < (1 + (8 / 3) * (2 / 3) ^ 569) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m569

theorem dc_neg_of_ge_m569 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 569)) / 16 + G / (64 * 3 ^ 569))
        + epeakE s 569)
    (hs : 1549 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m569

theorem threshold_m570 : epeakE 1551 570 < (1 + (8 / 3) * (2 / 3) ^ 570) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1551) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1551) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1551 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 569) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 570) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 571) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 570) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m570 {s : ℕ} (hs : 1551 ≤ s) :
    epeakE s 570 < (1 + (8 / 3) * (2 / 3) ^ 570) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m570

theorem dc_neg_of_ge_m570 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 570)) / 16 + G / (64 * 3 ^ 570))
        + epeakE s 570)
    (hs : 1551 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m570

theorem threshold_m571 : epeakE 1554 571 < (1 + (8 / 3) * (2 / 3) ^ 571) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1554) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1554) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1554 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 570) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 571) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 572) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 571) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m571 {s : ℕ} (hs : 1554 ≤ s) :
    epeakE s 571 < (1 + (8 / 3) * (2 / 3) ^ 571) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m571

theorem dc_neg_of_ge_m571 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 571)) / 16 + G / (64 * 3 ^ 571))
        + epeakE s 571)
    (hs : 1554 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m571

theorem threshold_m572 : epeakE 1557 572 < (1 + (8 / 3) * (2 / 3) ^ 572) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1557) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1557) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1557 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 571) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 572) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 573) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 572) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m572 {s : ℕ} (hs : 1557 ≤ s) :
    epeakE s 572 < (1 + (8 / 3) * (2 / 3) ^ 572) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m572

theorem dc_neg_of_ge_m572 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 572)) / 16 + G / (64 * 3 ^ 572))
        + epeakE s 572)
    (hs : 1557 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m572

theorem threshold_m573 : epeakE 1559 573 < (1 + (8 / 3) * (2 / 3) ^ 573) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1559) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1559) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1559 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 572) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 573) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 574) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 573) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m573 {s : ℕ} (hs : 1559 ≤ s) :
    epeakE s 573 < (1 + (8 / 3) * (2 / 3) ^ 573) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m573

theorem dc_neg_of_ge_m573 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 573)) / 16 + G / (64 * 3 ^ 573))
        + epeakE s 573)
    (hs : 1559 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m573

theorem threshold_m574 : epeakE 1562 574 < (1 + (8 / 3) * (2 / 3) ^ 574) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1562) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1562) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1562 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 573) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 574) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 575) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 574) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m574 {s : ℕ} (hs : 1562 ≤ s) :
    epeakE s 574 < (1 + (8 / 3) * (2 / 3) ^ 574) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m574

theorem dc_neg_of_ge_m574 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 574)) / 16 + G / (64 * 3 ^ 574))
        + epeakE s 574)
    (hs : 1562 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m574

theorem threshold_m575 : epeakE 1565 575 < (1 + (8 / 3) * (2 / 3) ^ 575) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1565) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1565) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1565 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 574) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 575) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 576) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 575) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m575 {s : ℕ} (hs : 1565 ≤ s) :
    epeakE s 575 < (1 + (8 / 3) * (2 / 3) ^ 575) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m575

theorem dc_neg_of_ge_m575 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 575)) / 16 + G / (64 * 3 ^ 575))
        + epeakE s 575)
    (hs : 1565 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m575

end CollatzConjecture.EPeakDcThresholdsExt71
